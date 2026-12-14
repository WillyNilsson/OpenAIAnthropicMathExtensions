"""Arithmetic checks for the graph paper."""

from fractions import Fraction as Q
import unittest
from diagnostics import graph as g


class GraphTests(unittest.TestCase):
    def test_rectangle_and_matching(self):
        self.assertEqual(g.flow_test([[1,0],[0,2]],2),Q(2,3))
        self.assertEqual(g.flow_test([[1,1],[1,1]],2),1)
        self.assertEqual(g.flow_test([[1,1],[0,0]],2),0)
        self.assertEqual(g.flow_test([[1,0],[0,1]],3),0)
        with self.assertRaises(AssertionError):
            g.flow_test([[0,0],[0,0]],2)

    def test_equal_density_matrices(self):
        for k in (0,2,4):
            graph=g.same_spectra(k)
            self.assertEqual(len(graph),8)
            self.assertEqual(sorted(len(row) for row in graph),[2]*8)
            self.assertEqual([sum(j in row for row in graph) for j in range(10)],
                             [4,4]+[1]*8)
            self.assertEqual(g.tensor_success(graph,2),g.graph_formula(k,2))
        self.assertEqual(g.graph_formula(0,3),Q(32,51))
        self.assertEqual(g.graph_formula(2,7),Q(1,128))
        self.assertEqual(g.graph_formula(4,4),0)
        with self.assertRaises(AssertionError):
            g.same_spectra(1)

    def test_exact_fidelity_certificates(self):
        for k,floor in zip((0,2,4),(93301270189,85068910116,72855339059)):
            lo,hi=map(Q,g.fidelity_one(k))
            self.assertEqual(lo,Q(floor,10**11))
            self.assertEqual(hi-lo,Q(1,10**11))
            self.assertGreater(lo,g.graph_formula(k,1))

    def test_graph_entropy(self):
        self.assertEqual(g.entropy_checks()[1][1:],["1.55061029521","1.55061029522"])
        self.assertEqual(g.rational_qubits(),255)
        self.assertEqual(g.spectrum_gap_checks(),60)

    def test_solver_encloses(self):
        for t in ([[1,0],[0,1]],[[1,1],[1,0]],[[1,1,1],[1,0,1]],[[0,0],[7,4]]):
            a,b=g.solve(t,steps=0)
            x,y=g.solve(t)
            self.assertLessEqual(max(a,x),min(b,y))
        self.assertEqual(g.solve([[1]]),(0,0))
        for x in range(-10,10):
            self.assertEqual(g.log_bounds(Q(2)**x),(x,x))

    def test_invalid_certificates(self):
        for t in ([[0]],[[1,-1],[0,1]],[[1,2],[1]]):
            with self.assertRaises(AssertionError):
                g.solve(t)
        with self.assertRaises(AssertionError):
            g.price_bounds([[1,0],[0,2]],[1,0],[1,0])
        with self.assertRaises(AssertionError):
            g.log_bounds(0)
        with self.assertRaises(AssertionError):
            g.scaled_graphs(0)

    def test_auxiliary_teaches_a_different_tail(self):
        trial=g.auxiliary_example()
        self.assertEqual(list(map(Q,trial["envelope"])),[Q(1,2),Q(1,5),Q(1,5),Q(1,10)])
        self.assertEqual(Q(trial["before"]),Q(127,200))
        self.assertEqual(Q(trial["gain_per_unit"]),Q(27,200))

    def test_strict_separation(self):
        trial=g.feedback_threshold()
        self.assertEqual(Q(trial["threshold"]),Q(118,125))
        self.assertLess((3*Q(trial["upper"])/5)**125,2**236)

    def test_dimension_boundary(self):
        control=g.rank_boundary()
        self.assertEqual((control["targets"],control["types"]),(873,99))
        self.assertEqual((Q(control["full"]),Q(control["near"])),(Q(1,4),Q(1,2)))
        self.assertEqual(g.flow_test([[3,4],[1,0]],2),Q(1,4))
        for a,b,c,d in ((1,1,1,1),(3,4,0,1),(1,3,5,2),(1,0,0,0)):
            p=Q(2*min(a+b,c+d,a+c,b+d),a+b+c+d)
            self.assertEqual(g.flow_test([[a,b],[c,d]],2),p)
            self.assertEqual(p,Q(2*(min(a,d)+min(b,c)),a+b+c+d))

    def test_type_network(self):
        for table in ([[1,2],[0,2]],[[2,1],[1,1]],[[1,2,0],[1,3,2],[0,0,1]]):
            for k in range(1,len(table)+1):
                n=len(table)
                edges=[(i,n+j,u) for i,row in enumerate(table) for j,u in enumerate(row) if u]
                self.assertEqual(g.weighted_flow([1]*n,[1]*n,edges,k,sum(map(sum,table))),
                                 g.flow_test(table,k))
        self.assertEqual(g.word_type_comparison([[2,1],[0,1]],2,[4]),(1,1,0))

    def test_delayed_gain(self):
        self.assertEqual(g.delayed_gains(),{"rational_flows":68,"sizes":100})

    def test_hundredfold_example(self):
        from itertools import product
        p=[[1,1,299],[1,1,299],[299,299,299]]
        w=list(product(range(3),repeat=2))
        edges=[(i,9+j,p[a][c]*p[b][d])
               for i,(a,b) in enumerate(w) for j,(c,d) in enumerate(w)]
        one=g.flow_test(p,3)
        two=g.weighted_flow([1]*9,[1]*9,edges,9,1499**2)
        self.assertEqual(one,Q(12,1499))
        self.assertEqual(two,100*one**2)
