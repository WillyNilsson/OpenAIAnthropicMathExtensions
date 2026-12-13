"""Regression checks for the two-recipient arguments."""
from fractions import Fraction as Q
import unittest
from diagnostics import assistance as a


class AssistanceTests(unittest.TestCase):
    def test_exact_counts(self):
        a.compare_small()
        self.assertEqual(a.thresholds(3),(Q(4,9),Q(16,81)))

    def test_concave_majorant(self):
        t = [Q(1,4)]*4
        self.assertEqual(a.binned_optimum([0,0,0,1],t),t)
        self.assertEqual(a.binned_optimum([1,0,0,0],t),[1,0,0,0])
        self.assertEqual(a.binned_optimum([Q(1,2),0,Q(1,2),0],t),
                         [Q(1,2),Q(1,4),Q(1,4),0])
        with self.assertRaises(AssertionError):
            a.binned_optimum(t,[1,0,0,0])

    def test_rank_crossing(self):
        states = dict(a.orientations())
        self.assertFalse(states[186])
        self.assertTrue(states[188])
        self.assertFalse(states[189])

    def test_many_group_base(self):
        bounds = a.w_constant()
        lo,hi = map(Q,bounds["minimum"])
        self.assertLess(lo,hi)
        self.assertLessEqual(hi-lo,Q(1,10**11))
        self.assertLess(hi,Q(3,5))

    def test_rectangle_and_matching(self):
        self.assertEqual(a.flow_test([[1,0],[0,2]],2),Q(2,3))
        self.assertEqual(a.flow_test([[1,1],[1,1]],2),1)
        self.assertEqual(a.flow_test([[1,1],[0,0]],2),0)
        self.assertEqual(a.flow_test([[1,0],[0,1]],3),0)
        with self.assertRaises(AssertionError):
            a.flow_test([[0,0],[0,0]],2)

    def test_sign_frame_constants(self):
        row = a.sign_moment()
        self.assertEqual(row["maximum_ratio"],"32/5")
        self.assertEqual(row["minimum_positive"],"3/16")
        self.assertEqual(row["forms"],2**10)
        self.assertLess(Q(1,128),Q(1,108))

    def test_equal_density_matrices(self):
        for k in (0,2,4):
            graph=a.same_spectra(k)
            self.assertEqual(len(graph),8)
            self.assertEqual(sorted(len(row) for row in graph),[2]*8)
            self.assertEqual([sum(j in row for row in graph) for j in range(10)],
                             [4,4]+[1]*8)
            self.assertEqual(a.tensor_success(graph,2),a.graph_formula(k,2))
        self.assertEqual(a.graph_formula(0,3),Q(32,51))
        self.assertEqual(a.graph_formula(2,7),Q(1,128))
        self.assertEqual(a.graph_formula(4,4),0)
        with self.assertRaises(AssertionError):
            a.same_spectra(1)

    def test_exact_fidelity_certificates(self):
        for k,floor in zip((0,2,4),(93301270189,85068910116,72855339059)):
            lo,hi=map(Q,a.fidelity_one(k))
            self.assertEqual(lo,Q(floor,10**11))
            self.assertEqual(hi-lo,Q(1,10**11))
            self.assertGreater(lo,a.graph_formula(k,1))
