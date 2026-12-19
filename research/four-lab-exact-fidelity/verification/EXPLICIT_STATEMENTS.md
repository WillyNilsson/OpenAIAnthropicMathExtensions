# Explicit definitions and theorem signatures

These definitions and signatures are copied verbatim from the completed compiled audit at proof source `4e405bbbfcf61368220246660906c034b6d247d0`. The original hosted audit log is retained at [ObservationExactFidelityAudit.log](hosted/four-lab-exact-fidelity-verified/ObservationExactFidelityAudit.log), SHA-256 `6e3816b52401c445e6f7dae53528499cc01330d94a0dc2a06ab0eb41dc146600`. The source audit uses `pp.explicit true` for these records. This extract is a readable index; the original log, frozen source, and `claims.json` remain the evidence.

```text
@[reducible] def Extensions.ObservationExactCoreOptimum.CoreChannel : (I J : Type) → [Fintype I] → [Fintype J] → Type :=
fun I J [Fintype I] [Fintype J] =>
  @LinearMap Complex Complex _ _ (@RingHom.id Complex _)
    (BellCompletion.Mat (ObservationExactCoreOptimum.CoreCutIndex I J))
    (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _
def Extensions.ObservationExactCoreOptimum.coreBellValues : {I J : Type} →
  [inst : Fintype I] →
    [inst_1 : Fintype J] →
      (@ObservationExactCoreOptimum.CoreChannel I J _ _ → Prop) →
        Matrix I J ObservationCodedOperators.Bit → Bool → Set Real :=
fun {I J} [Fintype I] [Fintype J] P H t =>
  @Set.ofPred Real fun v =>
    ∃ F,
      And (P F)
        (@Eq Real
          (@ObservationCodedFidelity.bellOverlap I _
            (@DFunLike.coe (@ObservationExactCoreOptimum.CoreChannel I J _ _)
              (BellCompletion.Mat (ObservationExactCoreOptimum.CoreCutIndex I J))
              (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
              _ F (@ObservationCodedCover.coreCut I J (@ObservationCodedStates.codedCore I J _ _ H t))))
          v)
def Extensions.ObservationExactLabelFidelity.bellValues : {I J L : Type} →
  [inst : Fintype I] →
    [inst_1 : Fintype J] →
      [inst_2 : Fintype L] →
        (@ObservationExactLabelFidelity.CutChannel I J L _ _ _ → Prop) →
          BellCompletion.Mat (ObservationCodedLabels.LabelCoreIndex I J L) → Set Real :=
fun {I J L} [Fintype I] [Fintype J] [Fintype L] P W =>
  @Set.ofPred Real fun v =>
    ∃ F,
      And (P F)
        (@Eq Real
          (@ObservationCodedFidelity.bellOverlap I _
            (@DFunLike.coe (@ObservationExactLabelFidelity.CutChannel I J L _ _ _)
              (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
              (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
              _ F (@ObservationLabeledCover.labelCut I J L W)))
          v)
structure Extensions.ObservationExactLabelFidelity.ExactBellOptimum {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  (H : Matrix I J ObservationCodedOperators.Bit) (W : BellCompletion.Mat (ObservationCodedLabels.LabelCoreIndex I J L))
  (v : Real) : Prop
number of parameters: 9
fields:
  Extensions.ObservationExactLabelFidelity.ExactBellOptimum.finiteDecoder : @ObservationFiniteLOCC.FiniteLOCC
      (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
      (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _
      (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
  Extensions.ObservationExactLabelFidelity.ExactBellOptimum.integralDecoder : @ObservationMeasuredLOCC.LocalIntegralClosure
      (@OfNat.ofNat Nat (nat_lit 2) _) (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
      (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _
      (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
  Extensions.ObservationExactLabelFidelity.ExactBellOptimum.decoderValue : @Eq Real
      (@ObservationCodedFidelity.bellOverlap I _
        (@DFunLike.coe
          (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
            (BellCompletion.Mat
              (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
            (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _)
          (BellCompletion.Mat
            (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
              (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
          (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _
          (@ObservationOperationalDecoder.highMap I J L _ _ _ H) (@ObservationLabeledCover.labelCut I J L W)))
      v
  Extensions.ObservationExactLabelFidelity.ExactBellOptimum.pptUpper : ∀
      (F : @ObservationExactLabelFidelity.CutChannel I J L _ _ _),
      @ObservationLocalOperations.IsPPTChannel
          (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
          (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
          (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ F →
        @LE.le Real _
          (@ObservationCodedFidelity.bellOverlap I _
            (@DFunLike.coe (@ObservationExactLabelFidelity.CutChannel I J L _ _ _)
              (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
              (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
              _ F (@ObservationLabeledCover.labelCut I J L W)))
          v
constructor:
  Extensions.ObservationExactLabelFidelity.ExactBellOptimum.mk {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {H : Matrix I J ObservationCodedOperators.Bit}
    {W : BellCompletion.Mat (ObservationCodedLabels.LabelCoreIndex I J L)} {v : Real}
    (finiteDecoder :
      @ObservationFiniteLOCC.FiniteLOCC (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
        (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
        (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _
        (@ObservationOperationalDecoder.highMap I J L _ _ _ H))
    (integralDecoder :
      @ObservationMeasuredLOCC.LocalIntegralClosure (@OfNat.ofNat Nat (nat_lit 2) _)
        (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
        (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
        (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _
        (@ObservationOperationalDecoder.highMap I J L _ _ _ H))
    (decoderValue :
      @Eq Real
        (@ObservationCodedFidelity.bellOverlap I _
          (@DFunLike.coe
            (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
              (BellCompletion.Mat
                (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                  (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
              (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _)
            (BellCompletion.Mat
              (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
            (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _
            (@ObservationOperationalDecoder.highMap I J L _ _ _ H) (@ObservationLabeledCover.labelCut I J L W)))
        v)
    (pptUpper :
      ∀ (F : @ObservationExactLabelFidelity.CutChannel I J L _ _ _),
        @ObservationLocalOperations.IsPPTChannel
            (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
            (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
            (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ F →
          @LE.le Real _
            (@ObservationCodedFidelity.bellOverlap I _
              (@DFunLike.coe (@ObservationExactLabelFidelity.CutChannel I J L _ _ _)
                (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
                (fun x =>
                  BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
                _ F (@ObservationLabeledCover.labelCut I J L W)))
            v) :
    @ObservationExactLabelFidelity.ExactBellOptimum I J L _ _ _ H W v
structure Extensions.ObservationExactFourLab.ExactFourLabCertificate {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  (n k : Nat) (H : Matrix I J ObservationCodedOperators.Bit) (p : L → Real) (c : L → Bool) : Prop
number of parameters: 11
parents:
  Extensions.ObservationExactFourLab.ExactFourLabCertificate.toOptimizedFourLabCertificate : @ObservationFourLabPolynomial.OptimizedFourLabCertificate
    I J L _ _ _ n k H p c
fields:
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.labelConditions : @ObservationRealLabelConditions.LabelConditions
      L _ k
      (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
        (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
          (@OfNat.ofNat Nat (nat_lit 2) _)))
      (@OfNat.ofNat Nat (nat_lit 131072) _) p c
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.fullRank : @Eq Nat
      (@Matrix.rank I J ObservationCodedOperators.Bit _ _ H) (@Fintype.card I _)
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.terminalDimension : @Eq Nat
      (@Fintype.card (ObservationCodedOperators.Bits I) _)
      (@HPow.hPow Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 2) _) (@Fintype.card I _))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.highPositive : @Matrix.PosSemidef
      (ObservationRealLabelQuantum.Source I J L) Complex _ _ _
      (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c)
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.highTrace : @Eq Complex
      (@Matrix.trace (ObservationRealLabelQuantum.Source I J L) Complex _ _
        (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))
      (@OfNat.ofNat Complex (nat_lit 1) _)
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.lowPositive : @Matrix.PosSemidef
      (ObservationRealLabelQuantum.Source I J L) Complex _ _ _
      (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c)
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.lowTrace : @Eq Complex
      (@Matrix.trace (ObservationRealLabelQuantum.Source I J L) Complex _ _
        (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))
      (@OfNat.ofNat Complex (nat_lit 1) _)
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.globalConjugation : @Eq
      (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
      (@HMul.hMul (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
        (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
        (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex) _
        (@HMul.hMul
          (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
          (BellCompletion.Mat (ObservationRealLabelQuantum.Source I J L))
          (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex) _
          (@Subtype.val
            (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
            (fun x =>
              @Membership.mem
                (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
                (@Submonoid
                  (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
                  _)
                _ (@Matrix.unitaryGroup (ObservationRealLabelQuantum.Source I J L) _ _ Complex _ _) x)
            (@ObservationRealLabelQuantum.realLabelUnitary I J L _ _ _ H c))
          (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))
        (@Matrix.conjTranspose (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L)
          Complex _
          (@Subtype.val
            (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
            (fun x =>
              @Membership.mem
                (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
                (@Submonoid
                  (Matrix (ObservationRealLabelQuantum.Source I J L) (ObservationRealLabelQuantum.Source I J L) Complex)
                  _)
                _ (@Matrix.unitaryGroup (ObservationRealLabelQuantum.Source I J L) _ _ Complex _ _) x)
            (@ObservationRealLabelQuantum.realLabelUnitary I J L _ _ _ H c))))
      (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c)
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.sameCharacteristicPolynomial : @Eq
      (@Polynomial Complex _)
      (@Matrix.charpoly Complex _ (ObservationRealLabelQuantum.Source I J L) _ _
        (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))
      (@Matrix.charpoly Complex _ (ObservationRealLabelQuantum.Source I J L) _ _
        (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.properReductions : ∀
      (S : Finset (Fin (@OfNat.ofNat Nat (nat_lit 4) _))),
      @Ne (Finset (Fin (@OfNat.ofNat Nat (nat_lit 4) _))) S (@Finset.univ (Fin (@OfNat.ofNat Nat (nat_lit 4) _)) _) →
        @Eq
          (Matrix
            (ObservationFourPartyMarginals.Retained S (ObservationCodedOperators.Bits I)
              (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
              (ObservationCodedOperators.Helper J))
            (ObservationFourPartyMarginals.Retained S (ObservationCodedOperators.Bits I)
              (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
              (ObservationCodedOperators.Helper J))
            Complex)
          (@ObservationFourPartyMarginals.reduction (ObservationCodedOperators.Bits I)
            (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
            (ObservationCodedOperators.Helper J) _ _ _ _ S
            (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))
          (@ObservationFourPartyMarginals.reduction (ObservationCodedOperators.Bits I)
            (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
            (ObservationCodedOperators.Helper J) _ _ _ _ S (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.blindThrough : ∀ (m : Nat),
      @LE.le Nat _ m k →
        @Eq
          (Matrix
            (Prod (Fin m → ObservationCodedStates.Retained I J) (Fin m → Prod L (ObservationCodedOperators.Helper J)))
            (Prod (Fin m → ObservationCodedStates.Retained I J) (Fin m → Prod L (ObservationCodedOperators.Helper J)))
            Complex)
          (@ObservationTensorHaar.jointTwirl (Fin m) (ObservationCodedStates.Retained I J)
            (Prod L (ObservationCodedOperators.Helper J)) _ _ _
            (@ObservationCodedLabels.helperView I J L (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c)))
          (@ObservationTensorHaar.jointTwirl (Fin m) (ObservationCodedStates.Retained I J)
            (Prod L (ObservationCodedOperators.Helper J)) _ _ _
            (@ObservationCodedLabels.helperView I J L (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c)))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.firstSignal : @Ne
      (Matrix
        (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
          (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
          (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
        (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
          (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
          (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
        Complex)
      (@ObservationLocalFrames.fourTwirl (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
        (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
        (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _
        (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))
      (@ObservationLocalFrames.fourTwirl (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
        (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
        (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _
        (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.hermitianWitness : ∃ O,
      And
        (@Matrix.IsHermitian Complex
          (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
            (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
            (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
          _ O)
        (And
          (∀
            (U :
              @ObservationLocalFrames.Frames (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _),
            @Commute
              (BellCompletion.Mat
                (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                  (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                  (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J)))
              _ O
              (@ObservationLocalFrames.frameMatrix (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _ U))
          (@Ne Real
            (@Matrix.trace
                (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                  (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                  (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                Complex _ _
                (@HMul.hMul
                  (BellCompletion.Mat
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J)))
                  (Matrix
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                    Complex)
                  (Matrix
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                    Complex)
                  _ O
                  (@ObservationLocalFrames.fourTwirl (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                    (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                    (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _
                    (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c)))).re
            (@Matrix.trace
                (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                  (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                  (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                Complex _ _
                (@HMul.hMul
                  (BellCompletion.Mat
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J)))
                  (Matrix
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                    Complex)
                  (Matrix
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                    (ObservationFourContraction.Grouped
                      (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                    Complex)
                  _ O
                  (@ObservationLocalFrames.fourTwirl (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                    (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                    (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _
                    (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c)))).re))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.highProtocol : @ObservationFiniteLOCC.FiniteLOCC
      (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
      (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _
      (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.highFidelity : @LE.le Real _
      (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
        (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
            (@OfNat.ofNat Nat (nat_lit 2) _))))
      (@ObservationCodedFidelity.bellOverlap I _
        (@DFunLike.coe
          (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
            (BellCompletion.Mat
              (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
            (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _)
          (BellCompletion.Mat
            (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
              (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
          (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _
          (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
          (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.lowProtocol : @ObservationFiniteLOCC.FiniteLOCC
      (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
      (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
      (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _
      (@ObservationRealLabelQuantum.realResetMap I J L _ _ _)
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.lowFidelity : @Eq Real
      (@ObservationCodedFidelity.bellOverlap I _
        (@DFunLike.coe
          (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
            (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
            (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _)
          (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
          (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _
          (@ObservationRealLabelQuantum.realResetMap I J L _ _ _)
          (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))))
      (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
        (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.lowConverse : ∀
      (F :
        @LinearMap Complex Complex _ _ (@RingHom.id Complex _)
          (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
          (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _),
      @ObservationLocalOperations.IsPPTChannel
          (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
          (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
          (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ F →
        @LE.le Real _
          (@ObservationCodedFidelity.bellOverlap I _
            (@DFunLike.coe
              (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
                (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
                (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _
                _)
              (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
              (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
              _ F
              (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))))
          (@HAdd.hAdd Real Real Real _
            (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
              (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
            (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
                (@OfNat.ofNat Nat (nat_lit 2) _))))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.helperD : @Eq Nat
      (@Fintype.card (ObservationCodedOperators.Helper J) _)
      (@HPow.hPow Nat Nat Nat _ (@Fintype.card (ObservationCodedOperators.Bits I) _) (@OfNat.ofNat Nat (nat_lit 8) _))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.helperC : @Eq Nat
      (@Fintype.card (Prod L (ObservationCodedOperators.Helper J)) _)
      (@HMul.hMul Nat Nat Nat _ (@Fintype.card L _)
        (@HPow.hPow Nat Nat Nat _ (@Fintype.card (ObservationCodedOperators.Bits I) _)
          (@OfNat.ofNat Nat (nat_lit 8) _)))
  Extensions.ObservationRealLabelQuantum.RealFourLabCertificate.helperC_bound : @LE.le Real _
      (@Nat.cast Real _ (@Fintype.card (Prod L (ObservationCodedOperators.Helper J)) _))
      (@HDiv.hDiv Real Real Real _
        (@HMul.hMul Real Real Real _
          (@HMul.hMul Real Real Real _ (@Nat.cast Real _ (@OfNat.ofNat Nat (nat_lit 131072) _))
            (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _)))
          (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
            (@OfNat.ofNat Nat (nat_lit 8) _)))
        (@HPow.hPow Real Nat Real _
          (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
            (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
              (@OfNat.ofNat Nat (nat_lit 2) _)))
          (@OfNat.ofNat Nat (nat_lit 2) _)))
  Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate.terminalBits : @Eq Nat (@Fintype.card I _) n
  Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate.codeWeight : @LE.le Real _
      (@ObservationCodeExistence.totalWeight I J _ _ H)
      (@HAdd.hAdd Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
        (@HPow.hPow Real Nat Real _
          (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 81) _) (@OfNat.ofNat Real (nat_lit 128) _)) n))
  Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate.helperCPolynomial : @LE.le Nat _
      (@Fintype.card (Prod L (ObservationCodedOperators.Helper J)) _)
      (@HMul.hMul Nat Nat Nat _
        (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 131072) _)
          (@HPow.hPow Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 3) _)))
        (@HPow.hPow Nat Nat Nat _ (@Fintype.card (ObservationCodedOperators.Bits I) _)
          (@OfNat.ofNat Nat (nat_lit 12) _)))
  Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate.lowConverseExponential : ∀
      (F :
        @LinearMap Complex Complex _ _ (@RingHom.id Complex _)
          (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
          (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _),
      @ObservationLocalOperations.IsPPTChannel
          (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
          (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
          (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ F →
        @LE.le Real _
          (@ObservationCodedFidelity.bellOverlap I _
            (@DFunLike.coe
              (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
                (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
                (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _
                _)
              (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
              (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
              _ F
              (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))))
          (@HAdd.hAdd Real Real Real _
            (@HDiv.hDiv Real Real Real _
              (@HAdd.hAdd Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
                (@HPow.hPow Real Nat Real _
                  (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 81) _) (@OfNat.ofNat Real (nat_lit 128) _))
                  n))
              (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
            (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
                (@OfNat.ofNat Nat (nat_lit 2) _))))
  Extensions.ObservationExactFourLab.ExactFourLabCertificate.fourFrameBlindThrough : @ObservationMomentNecessity.FourFrameBlindThrough
      I J L _ _ _ k H p c
  Extensions.ObservationExactFourLab.ExactFourLabCertificate.labelLower : @LE.le Real _
      (@HDiv.hDiv Real Real Real _
        (@HMul.hMul Real Real Real _ (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
          (@HPow.hPow Real Nat Real _ (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) n)
            (@OfNat.ofNat Nat (nat_lit 4) _)))
        (@OfNat.ofNat Real (nat_lit 2048) _))
      (@Nat.cast Real _ (@Fintype.card L _))
  Extensions.ObservationExactFourLab.ExactFourLabCertificate.helperCLower : @LE.le Real _
      (@HDiv.hDiv Real Real Real _
        (@HMul.hMul Real Real Real _ (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
          (@HPow.hPow Real Nat Real _ (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) n)
            (@OfNat.ofNat Nat (nat_lit 12) _)))
        (@OfNat.ofNat Real (nat_lit 2048) _))
      (@Nat.cast Real _ (@Fintype.card (Prod L (ObservationCodedOperators.Helper J)) _))
  Extensions.ObservationExactFourLab.ExactFourLabCertificate.highOptimum : @ObservationExactLabelFidelity.ExactBellOptimum
      I J L _ _ _ H (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c)
      (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
        (@HMul.hMul Real Real Real _ (@ObservationRealLabelConditions.falseMass L _ p c)
          (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
            (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
              (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))))))
  Extensions.ObservationExactFourLab.ExactFourLabCertificate.lowOptimum : @ObservationExactLabelFidelity.ExactBellOptimum
      I J L _ _ _ H (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c)
      (@HAdd.hAdd Real Real Real _
        (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
          (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
        (@HMul.hMul Real Real Real _ (@ObservationRealLabelConditions.falseMass L _ p c)
          (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
            (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
              (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))))))
  Extensions.ObservationExactFourLab.ExactFourLabCertificate.strictGap : @LT.lt Real _
      (@ObservationCodedFidelity.bellOverlap I _
        (@DFunLike.coe
          (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
            (BellCompletion.Mat
              (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
            (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _)
          (BellCompletion.Mat
            (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
              (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
          (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _
          (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
          (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))))
      (@ObservationCodedFidelity.bellOverlap I _
        (@DFunLike.coe
          (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
            (BellCompletion.Mat
              (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
            (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _)
          (BellCompletion.Mat
            (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
              (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
          (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _
          (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
          (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))))
  Extensions.ObservationExactFourLab.ExactFourLabCertificate.quantitativeGap : And
      (@LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _)
        (@HMul.hMul Real Real Real _
          (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
            (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 2) _)
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
                (@OfNat.ofNat Nat (nat_lit 2) _))))
          (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
            (@HDiv.hDiv Real Real Real _
              (@HAdd.hAdd Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
                (@HPow.hPow Real Nat Real _
                  (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 81) _) (@OfNat.ofNat Real (nat_lit 128) _))
                  n))
              (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))))))
      (@LE.le Real _
        (@HMul.hMul Real Real Real _
          (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
            (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 2) _)
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
                (@OfNat.ofNat Nat (nat_lit 2) _))))
          (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
            (@HDiv.hDiv Real Real Real _
              (@HAdd.hAdd Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
                (@HPow.hPow Real Nat Real _
                  (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 81) _) (@OfNat.ofNat Real (nat_lit 128) _))
                  n))
              (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))))
        (@HSub.hSub Real Real Real _
          (@ObservationCodedFidelity.bellOverlap I _
            (@DFunLike.coe
              (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
                (BellCompletion.Mat
                  (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                    (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
                (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _
                _)
              (BellCompletion.Mat
                (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                  (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
              (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
              _ (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
              (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))))
          (@ObservationCodedFidelity.bellOverlap I _
            (@DFunLike.coe
              (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
                (BellCompletion.Mat
                  (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                    (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
                (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _
                _)
              (BellCompletion.Mat
                (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                  (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
              (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
              _ (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
              (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))))))
constructor:
  Extensions.ObservationExactFourLab.ExactFourLabCertificate.mk {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {n k : Nat} {H : Matrix I J ObservationCodedOperators.Bit} {p : L → Real} {c : L → Bool}
    (toOptimizedFourLabCertificate : @ObservationFourLabPolynomial.OptimizedFourLabCertificate I J L _ _ _ n k H p c)
    (fourFrameBlindThrough : @ObservationMomentNecessity.FourFrameBlindThrough I J L _ _ _ k H p c)
    (labelLower :
      @LE.le Real _
        (@HDiv.hDiv Real Real Real _
          (@HMul.hMul Real Real Real _
            (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
            (@HPow.hPow Real Nat Real _ (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) n)
              (@OfNat.ofNat Nat (nat_lit 4) _)))
          (@OfNat.ofNat Real (nat_lit 2048) _))
        (@Nat.cast Real _ (@Fintype.card L _)))
    (helperCLower :
      @LE.le Real _
        (@HDiv.hDiv Real Real Real _
          (@HMul.hMul Real Real Real _
            (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
            (@HPow.hPow Real Nat Real _ (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) n)
              (@OfNat.ofNat Nat (nat_lit 12) _)))
          (@OfNat.ofNat Real (nat_lit 2048) _))
        (@Nat.cast Real _ (@Fintype.card (Prod L (ObservationCodedOperators.Helper J)) _)))
    (highOptimum :
      @ObservationExactLabelFidelity.ExactBellOptimum I J L _ _ _ H
        (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c)
        (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HMul.hMul Real Real Real _ (@ObservationRealLabelConditions.falseMass L _ p c)
            (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
                (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))))))
    (lowOptimum :
      @ObservationExactLabelFidelity.ExactBellOptimum I J L _ _ _ H
        (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c)
        (@HAdd.hAdd Real Real Real _
          (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
            (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
          (@HMul.hMul Real Real Real _ (@ObservationRealLabelConditions.falseMass L _ p c)
            (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
                (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))))))
    (strictGap :
      @LT.lt Real _
        (@ObservationCodedFidelity.bellOverlap I _
          (@DFunLike.coe
            (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
              (BellCompletion.Mat
                (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                  (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
              (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _)
            (BellCompletion.Mat
              (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
            (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _
            (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
            (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))))
        (@ObservationCodedFidelity.bellOverlap I _
          (@DFunLike.coe
            (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
              (BellCompletion.Mat
                (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                  (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
              (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _ _ _)
            (BellCompletion.Mat
              (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
            (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _
            (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
            (@ObservationLabeledCover.labelCut I J L (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c)))))
    (quantitativeGap :
      And
        (@LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _)
          (@HMul.hMul Real Real Real _
            (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 2) _)
                (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
                  (@OfNat.ofNat Nat (nat_lit 2) _))))
            (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HDiv.hDiv Real Real Real _
                (@HAdd.hAdd Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
                  (@HPow.hPow Real Nat Real _
                    (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 81) _) (@OfNat.ofNat Real (nat_lit 128) _))
                    n))
                (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))))))
        (@LE.le Real _
          (@HMul.hMul Real Real Real _
            (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 2) _)
                (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
                  (@OfNat.ofNat Nat (nat_lit 2) _))))
            (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HDiv.hDiv Real Real Real _
                (@HAdd.hAdd Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
                  (@HPow.hPow Real Nat Real _
                    (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 81) _) (@OfNat.ofNat Real (nat_lit 128) _))
                    n))
                (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))))
          (@HSub.hSub Real Real Real _
            (@ObservationCodedFidelity.bellOverlap I _
              (@DFunLike.coe
                (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
                  (BellCompletion.Mat
                    (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                      (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
                  (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _
                  _ _)
                (BellCompletion.Mat
                  (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                    (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
                (fun x =>
                  BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
                _ (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
                (@ObservationLabeledCover.labelCut I J L
                  (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))))
            (@ObservationCodedFidelity.bellOverlap I _
              (@DFunLike.coe
                (@LinearMap Complex Complex _ _ (@RingHom.id Complex _)
                  (BellCompletion.Mat
                    (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                      (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
                  (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _
                  _ _)
                (BellCompletion.Mat
                  (Prod (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
                    (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))))
                (fun x =>
                  BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
                _ (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
                (@ObservationLabeledCover.labelCut I J L
                  (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))))))) :
    @ObservationExactFourLab.ExactFourLabCertificate I J L _ _ _ n k H p c
field notation resolution order:
  Extensions.ObservationExactFourLab.ExactFourLabCertificate, Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate, Extensions.ObservationRealLabelQuantum.RealFourLabCertificate
def Extensions.ObservationErasureProfile.erasedColumns : {I J : Type} →
  Matrix I J ObservationCodedOperators.Bit → (S : Finset J) → Matrix I (↥S) ObservationCodedOperators.Bit :=
fun {I J} H S i j => H i (@Subtype.val J (fun x => @Membership.mem J (Finset J) _ S x) j)
def Extensions.ObservationErasureProfile.erasureGuessProbability : {I J : Type} →
  [Fintype I] → Matrix I J ObservationCodedOperators.Bit → Finset J → ObservationCodedOperators.Bits I → Real :=
fun {I J} [Fintype I] H S x =>
  @HDiv.hDiv Real Real Real _
    (@Nat.cast Real _
      (@Fintype.card
        (@Subtype (ObservationCodedOperators.Bits ↥S) fun y =>
          @Eq (ObservationCodedOperators.Bits I)
            (@ObservationCodedPreparation.forwardWord I ↥S _ (@ObservationErasureProfile.erasedColumns I J H S) y) x)
        _))
    (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits ↥S) _))
def Extensions.ObservationErasureProfile.erasureSuccess : {I J : Type} →
  [Fintype I] → Matrix I J ObservationCodedOperators.Bit → Finset J → Real :=
fun {I J} [Fintype I] H S =>
  @ObservationErasureProfile.erasureGuessProbability I J _ H S
    (@OfNat.ofNat (ObservationCodedOperators.Bits I) (nat_lit 0) _)
def Extensions.ObservationErasureProfile.halfErasureSuccess : {I J : Type} →
  [Fintype I] → [Fintype J] → Matrix I J ObservationCodedOperators.Bit → Real :=
fun {I J} [Fintype I] [Fintype J] H =>
  @HDiv.hDiv Real Real Real _
    (∑ S ∈ @Finset.powerset J (@Finset.univ J _), @ObservationErasureProfile.erasureSuccess I J _ H S)
    (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) (@Fintype.card J _))
Extensions.ObservationExactDecoder.decode_type_one_core_apply {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) (a b : ObservationCodedDecoder.Terminal I) :
  @Eq Complex (@ObservationCodedDecoder.decode I J _ _ H (@ObservationCodedStates.codedCore I J _ _ H true) a b)
    (@ite Complex
      (And
        (@Eq (ObservationCodedOperators.Bits I)
          (@Prod.fst (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) a)
          (@Prod.snd (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) a))
        (@Eq (ObservationCodedOperators.Bits I)
          (@Prod.fst (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) b)
          (@Prod.snd (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) b)))
      _
      (@HMul.hMul Complex Complex Complex _
        (@Inv.inv Complex _ (@Nat.cast Complex _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
        ↑(@ObservationCodeExistence.wordWeight I J _ _ H
            (@HAdd.hAdd (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
              (ObservationCodedOperators.Bits I) _
              (@Prod.fst (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) a)
              (@Prod.fst (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) b))))
      (@OfNat.ofNat Complex (nat_lit 0) _))
Extensions.ObservationExactDecoder.bellOverlap_decode_codedCore {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) (t : Bool) :
  @Eq Real
    (@ObservationCodedFidelity.bellOverlap I _
      (@ObservationCodedDecoder.decode I J _ _ H (@ObservationCodedStates.codedCore I J _ _ H t)))
    (@ite Real (@Eq Bool t true) _
      (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
        (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
      (@OfNat.ofNat Real (nat_lit 1) _))
Extensions.ObservationExactIntegralDecoder.highMap_localIntegralClosure {I J L : Type} [Fintype I] [Fintype J]
  [Fintype L] (H : Matrix I J ObservationCodedOperators.Bit) :
  @ObservationMeasuredLOCC.LocalIntegralClosure (@OfNat.ofNat Nat (nat_lit 2) _)
    (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
    (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
    (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _
    (@ObservationOperationalDecoder.highMap I J L _ _ _ H)
Extensions.ObservationExactCoreOptimum.coreMap_exact {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) (t : Bool) :
  @Eq Real
    (@ObservationCodedFidelity.bellOverlap I _
      (@DFunLike.coe (@ObservationExactCoreOptimum.CoreChannel I J _ _)
        (BellCompletion.Mat (ObservationExactCoreOptimum.CoreCutIndex I J))
        (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _
        (@ObservationExactCoreOptimum.coreMap I J _ _ H)
        (@ObservationCodedCover.coreCut I J (@ObservationCodedStates.codedCore I J _ _ H t))))
    (@ite Real (@Eq Bool t true) _
      (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
        (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
      (@OfNat.ofNat Real (nat_lit 1) _))
Extensions.ObservationExactCoreOptimum.codedCore_ppt_bound {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) (t : Bool) (F : @ObservationExactCoreOptimum.CoreChannel I J _ _)
  (hF :
    @ObservationLocalOperations.IsPPTChannel
      (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
      (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Bits I)
      (ObservationCodedOperators.Bits I) _ _ _ _ F) :
  @LE.le Real _
    (@ObservationCodedFidelity.bellOverlap I _
      (@DFunLike.coe (@ObservationExactCoreOptimum.CoreChannel I J _ _)
        (BellCompletion.Mat (ObservationExactCoreOptimum.CoreCutIndex I J))
        (fun x => BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ F
        (@ObservationCodedCover.coreCut I J (@ObservationCodedStates.codedCore I J _ _ H t))))
    (@ite Real (@Eq Bool t true) _
      (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
        (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
      (@OfNat.ofNat Real (nat_lit 1) _))
Extensions.ObservationExactCoreOptimum.codedCore_finiteLOCC_maximum {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) (t : Bool) :
  @IsGreatest Real _
    (@ObservationExactCoreOptimum.coreBellValues I J _ _
      (fun F =>
        @ObservationFiniteLOCC.FiniteLOCC (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
          (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
          (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _ F)
      H t)
    (@ite Real (@Eq Bool t true) _
      (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
        (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
      (@OfNat.ofNat Real (nat_lit 1) _))
Extensions.ObservationExactCoreOptimum.codedCore_localIntegralClosure_maximum {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) (t : Bool) :
  @IsGreatest Real _
    (@ObservationExactCoreOptimum.coreBellValues I J _ _
      (fun F =>
        ∃ n,
          @ObservationMeasuredLOCC.LocalIntegralClosure n
            (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
            (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
            (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _ F)
      H t)
    (@ite Real (@Eq Bool t true) _
      (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
        (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
      (@OfNat.ofNat Real (nat_lit 1) _))
Extensions.ObservationExactCoreOptimum.codedCore_ppt_maximum {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) (t : Bool) :
  @IsGreatest Real _
    (@ObservationExactCoreOptimum.coreBellValues I J _ _
      (fun F =>
        @ObservationLocalOperations.IsPPTChannel
          (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
          (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
          (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ F)
      H t)
    (@ite Real (@Eq Bool t true) _
      (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
        (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
      (@OfNat.ofNat Real (nat_lit 1) _))
Extensions.ObservationExactLabelFidelity.labelled_exact_optimum {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  (H : Matrix I J ObservationCodedOperators.Bit) (p : L → Real)
  (hp : ∀ (l : L), @LE.le Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l)) (c : L → Bool) :
  @ObservationExactLabelFidelity.ExactBellOptimum I J L _ _ _ H
    (@ObservationCodedLabels.labelledCore I J L _ _ H (fun l => ↑(p l)) c)
    (@ObservationLabeledCover.labelFidelityBound I J L _ _ _ H p c)
Extensions.ObservationExactLabelFidelity.real_sources_exact_optima {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  (H : Matrix I J ObservationCodedOperators.Bit) (p : L → Real)
  (hp : ∀ (l : L), @LE.le Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l)) (c : L → Bool)
  (hsum : @Eq Real (∑ l, p l) (@OfNat.ofNat Real (nat_lit 1) _)) :
  And
    (@ObservationExactLabelFidelity.ExactBellOptimum I J L _ _ _ H
      (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c)
      (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
        (@HMul.hMul Real Real Real _ (@ObservationRealLabelConditions.falseMass L _ p c)
          (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
            (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
              (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))))))
    (@ObservationExactLabelFidelity.ExactBellOptimum I J L _ _ _ H
      (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c)
      (@HAdd.hAdd Real Real Real _
        (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
          (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
        (@HMul.hMul Real Real Real _ (@ObservationRealLabelConditions.falseMass L _ p c)
          (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
            (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
              (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))))))
Extensions.ObservationExactLabelFidelity.ExactBellOptimum.finiteLOCC_maximum {I J L : Type} [Fintype I] [Fintype J]
  [Fintype L] {H : Matrix I J ObservationCodedOperators.Bit}
  {W : BellCompletion.Mat (ObservationCodedLabels.LabelCoreIndex I J L)} {v : Real}
  (h : @ObservationExactLabelFidelity.ExactBellOptimum I J L _ _ _ H W v) :
  @IsGreatest Real _
    (@ObservationExactLabelFidelity.bellValues I J L _ _ _
      (fun F =>
        @ObservationFiniteLOCC.FiniteLOCC (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
          (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
          (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _ F)
      W)
    v
Extensions.ObservationExactLabelFidelity.ExactBellOptimum.localIntegralClosure_maximum {I J L : Type} [Fintype I]
  [Fintype J] [Fintype L] {H : Matrix I J ObservationCodedOperators.Bit}
  {W : BellCompletion.Mat (ObservationCodedLabels.LabelCoreIndex I J L)} {v : Real}
  (h : @ObservationExactLabelFidelity.ExactBellOptimum I J L _ _ _ H W v) :
  @IsGreatest Real _
    (@ObservationExactLabelFidelity.bellValues I J L _ _ _
      (fun F =>
        ∃ n,
          @ObservationMeasuredLOCC.LocalIntegralClosure n
            (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
            (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
            (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ _ _ _ _ F)
      W)
    v
Extensions.ObservationExactLabelFidelity.ExactBellOptimum.ppt_maximum {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {H : Matrix I J ObservationCodedOperators.Bit} {W : BellCompletion.Mat (ObservationCodedLabels.LabelCoreIndex I J L)}
  {v : Real} (h : @ObservationExactLabelFidelity.ExactBellOptimum I J L _ _ _ H W v) :
  @IsGreatest Real _
    (@ObservationExactLabelFidelity.bellValues I J L _ _ _
      (fun F =>
        @ObservationLocalOperations.IsPPTChannel
          (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Helper J))
          (Prod (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J)))
          (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I) _ _ _ _ F)
      W)
    v
Extensions.ObservationErasureProfile.erasureGuessProbability_eq_rank {I J : Type} [Fintype I]
  (H : Matrix I J ObservationCodedOperators.Bit) (S : Finset J) (x : ObservationCodedOperators.Bits I) :
  @Eq Real (@ObservationErasureProfile.erasureGuessProbability I J _ H S x)
    (@ite Real
      (∃ y,
        @Eq (ObservationCodedOperators.Bits I)
          (@ObservationCodedPreparation.forwardWord I ↥S _ (@ObservationErasureProfile.erasedColumns I J H S) y) x)
      _
      (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
        (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _)
          (@Matrix.rank I (↥S) ObservationCodedOperators.Bit _ _ (@ObservationErasureProfile.erasedColumns I J H S))))
      (@OfNat.ofNat Real (nat_lit 0) _))
Extensions.ObservationErasureProfile.erasureGuessProbability_le {I J : Type} [Fintype I]
  (H : Matrix I J ObservationCodedOperators.Bit) (S : Finset J) (x : ObservationCodedOperators.Bits I) :
  @LE.le Real _ (@ObservationErasureProfile.erasureGuessProbability I J _ H S x)
    (@ObservationErasureProfile.erasureSuccess I J _ H S)
Extensions.ObservationErasureProfile.randomized_erasure_guess_le {I J : Type} [Fintype I]
  (H : Matrix I J ObservationCodedOperators.Bit) (S : Finset J) (q : ObservationCodedOperators.Bits I → Real)
  (hq : ∀ (x : ObservationCodedOperators.Bits I), @LE.le Real _ (@OfNat.ofNat Real (nat_lit 0) _) (q x))
  (hqn : @Eq Real (∑ x, q x) (@OfNat.ofNat Real (nat_lit 1) _)) :
  @LE.le Real _
    (∑ x, @HMul.hMul Real Real Real _ (q x) (@ObservationErasureProfile.erasureGuessProbability I J _ H S x))
    (@ObservationErasureProfile.erasureSuccess I J _ H S)
Extensions.ObservationErasureProfile.shifted_erasure_guess_probability {I J : Type} [Fintype I]
  (H : Matrix I J ObservationCodedOperators.Bit) (S : Finset J) (known guess : ObservationCodedOperators.Bits I) :
  @Eq Real
    (@HDiv.hDiv Real Real Real _
      (@Nat.cast Real _
        (@Fintype.card
          (@Subtype (ObservationCodedOperators.Bits ↥S) fun y =>
            @Eq (ObservationCodedOperators.Bits I)
              (@HAdd.hAdd (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                (ObservationCodedOperators.Bits I) _ known
                (@ObservationCodedPreparation.forwardWord I ↥S _ (@ObservationErasureProfile.erasedColumns I J H S) y))
              guess)
          _))
      (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits ↥S) _)))
    (@ObservationErasureProfile.erasureGuessProbability I J _ H S
      (@HSub.hSub (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
        (ObservationCodedOperators.Bits I) _ guess known))
Extensions.ObservationErasureProfile.erasureSuccess_eq_character_count {I J : Type} [Fintype I]
  (H : Matrix I J ObservationCodedOperators.Bit) (S : Finset J) :
  @Eq Real (@ObservationErasureProfile.erasureSuccess I J _ H S)
    (@HDiv.hDiv Real Real Real _
      (@Nat.cast Real _
        (@Fintype.card
          (@Subtype (ObservationCodedOperators.Bits I) fun u =>
            ∀ (j : J),
              @Membership.mem J (Finset J) _ S j →
                @Eq ObservationCodedOperators.Bit (@ObservationCodedOperators.codeWord I J _ H u j)
                  (@OfNat.ofNat ObservationCodedOperators.Bit (nat_lit 0) _))
          _))
      (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
Extensions.ObservationErasureProfile.halfErasureSuccess_eq_rank_average {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) :
  @Eq Real (@ObservationErasureProfile.halfErasureSuccess I J _ _ H)
    (@HDiv.hDiv Real Real Real _
      (∑ S ∈ @Finset.powerset J (@Finset.univ J _),
        @HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _)
            (@Matrix.rank I (↥S) ObservationCodedOperators.Bit _ _ (@ObservationErasureProfile.erasedColumns I J H S))))
      (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) (@Fintype.card J _)))
Extensions.ObservationErasureProfile.halfErasureSuccess_eq_totalWeight {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) :
  @Eq Real (@ObservationErasureProfile.halfErasureSuccess I J _ _ H)
    (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
      (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
Extensions.ObservationErasureProfile.bellOverlap_decode_type_one_eq_halfErasure {I J : Type} [Fintype I] [Fintype J]
  (H : Matrix I J ObservationCodedOperators.Bit) :
  @Eq Real
    (@ObservationCodedFidelity.bellOverlap I _
      (@ObservationCodedDecoder.decode I J _ _ H (@ObservationCodedStates.codedCore I J _ _ H true)))
    (@ObservationErasureProfile.halfErasureSuccess I J _ _ H)
Extensions.ObservationExactFourLab.optimized_exact_gap_bounds {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {n k : Nat} (H : Matrix I J ObservationCodedOperators.Bit) (p : L → Real) (c : L → Bool)
  (hc : @ObservationFourLabPolynomial.OptimizedFourLabCertificate I J L _ _ _ n k H p c)
  (hn : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 1) _) n) :
  And
    (@LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _)
      (@HMul.hMul Real Real Real _
        (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 2) _)
            (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
              (@OfNat.ofNat Nat (nat_lit 2) _))))
        (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HDiv.hDiv Real Real Real _
            (@HAdd.hAdd Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HPow.hPow Real Nat Real _
                (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 81) _) (@OfNat.ofNat Real (nat_lit 128) _)) n))
            (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))))))
    (@LE.le Real _
      (@HMul.hMul Real Real Real _
        (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 2) _)
            (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
              (@OfNat.ofNat Nat (nat_lit 2) _))))
        (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HDiv.hDiv Real Real Real _
            (@HAdd.hAdd Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HPow.hPow Real Nat Real _
                (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 81) _) (@OfNat.ofNat Real (nat_lit 128) _)) n))
            (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))))
      (@HSub.hSub Real Real Real _
        (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HMul.hMul Real Real Real _ (@ObservationRealLabelConditions.falseMass L _ p c)
            (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
                (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))))))
        (@HAdd.hAdd Real Real Real _
          (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
            (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
          (@HMul.hMul Real Real Real _ (@ObservationRealLabelConditions.falseMass L _ p c)
            (@HSub.hSub Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
              (@HDiv.hDiv Real Real Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
                (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))))))))
Extensions.ObservationExactFourLab.exists_fourLab_exact_fidelity (n k : Nat)
  (hn : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 1) _) n) (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 3) _) k) :
  ∃ ℓ H p c,
    @ObservationExactFourLab.ExactFourLabCertificate (Fin n)
      (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n)) (Fin ℓ) _ _ _ n k H p c

```
