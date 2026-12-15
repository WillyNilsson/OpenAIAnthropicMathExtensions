# Actual printed definitions and endpoint signatures

Proof source: `c832b4ba6f676325a2af6d11d8016a1d9c134c1b`.

The block below is copied verbatim from the definition/signature section of the clean strict-build audit, after its complete 1,124-row theorem inventory. Implicit arguments and instance parameters are made explicit by the source audit. The original run receipts separately determine completion of the fresh replay and raw-body audit. This excerpt does not replace those receipts.

Original audit log SHA-256: `dc5e7cfb7b9bd2870f2165b3ceb33f4877029c6a0a97bd43eaec0318d8d7357b`.

```lean
structure Extensions.ObservationLabelAdmissible.MomentFamily {L : Type} [Fintype L] (k : Nat) (δ : Real) (p : L → Real)
  (c : L → Bool) : Prop
number of parameters: 6
fields:
  Extensions.ObservationLabelAdmissible.MomentFamily.positive : ∀ (l : L),
      @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l)
  Extensions.ObservationLabelAdmissible.MomentFamily.total : @Eq Real (∑ l, p l) (@OfNat.ofNat Real (nat_lit 1) _)
  Extensions.ObservationLabelAdmissible.MomentFamily.falseMass_le : @LE.le Real _
      (@ObservationRealLabelConditions.falseMass L _ p c) δ
  Extensions.ObservationLabelAdmissible.MomentFamily.moments : ∀ (j : Nat),
      @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 2) _) j →
        @LE.le Nat _ j k →
          @Eq Real (@ObservationRealLabelConditions.signedMoment L _ p c j) (@OfNat.ofNat Real (nat_lit 0) _)
constructor:
  Extensions.ObservationLabelAdmissible.MomentFamily.mk {L : Type} [Fintype L] {k : Nat} {δ : Real} {p : L → Real}
    {c : L → Bool} (positive : ∀ (l : L), @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l))
    (total : @Eq Real (∑ l, p l) (@OfNat.ofNat Real (nat_lit 1) _))
    (falseMass_le : @LE.le Real _ (@ObservationRealLabelConditions.falseMass L _ p c) δ)
    (moments :
      ∀ (j : Nat),
        @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 2) _) j →
          @LE.le Nat _ j k →
            @Eq Real (@ObservationRealLabelConditions.signedMoment L _ p c j) (@OfNat.ofNat Real (nat_lit 0) _)) :
    @ObservationLabelAdmissible.MomentFamily L _ k δ p c
def Extensions.ObservationLabelAdmissible.FeasibleCount : Nat → Real → Nat → Prop :=
fun k δ ℓ => ∃ p c, @ObservationLabelAdmissible.MomentFamily (Fin ℓ) _ k δ p c
def Extensions.ObservationLabelAdmissible.ExactFeasibleCount : Nat → Real → Nat → Prop :=
fun k δ ℓ =>
  ∃ p c,
    And (@ObservationLabelAdmissible.MomentFamily (Fin ℓ) _ k δ p c)
      (@Ne Real
        (@ObservationRealLabelConditions.signedMoment (Fin ℓ) _ p c
          (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
        (@OfNat.ofNat Real (nat_lit 0) _))
structure Extensions.ObservationRealLabelConditions.LabelConditions {L : Type} [Fintype L] (k : Nat) (δ : Real)
  (C : Nat) (p : L → Real) (c : L → Bool) : Prop
number of parameters: 7
fields:
  Extensions.ObservationRealLabelConditions.LabelConditions.positive : ∀ (l : L),
      @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l)
  Extensions.ObservationRealLabelConditions.LabelConditions.total : @Eq Real (∑ l, p l)
      (@OfNat.ofNat Real (nat_lit 1) _)
  Extensions.ObservationRealLabelConditions.LabelConditions.falseMass_le : @LE.le Real _
      (@ObservationRealLabelConditions.falseMass L _ p c) δ
  Extensions.ObservationRealLabelConditions.LabelConditions.moments : ∀ (j : Nat),
      @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 2) _) j →
        @LE.le Nat _ j k →
          @Eq Real (@ObservationRealLabelConditions.signedMoment L _ p c j) (@OfNat.ofNat Real (nat_lit 0) _)
  Extensions.ObservationRealLabelConditions.LabelConditions.nextMoment : @Ne Real
      (@ObservationRealLabelConditions.signedMoment L _ p c
        (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
      (@OfNat.ofNat Real (nat_lit 0) _)
  Extensions.ObservationRealLabelConditions.LabelConditions.cardLower : @LE.le Nat _ k (@Fintype.card L _)
  Extensions.ObservationRealLabelConditions.LabelConditions.cardUpper : @LE.le Real _
      (@Nat.cast Real _ (@Fintype.card L _))
      (@HDiv.hDiv Real Real Real _
        (@HMul.hMul Real Real Real _ (@Nat.cast Real _ C)
          (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _)))
        (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _)))
constructor:
  Extensions.ObservationRealLabelConditions.LabelConditions.mk {L : Type} [Fintype L] {k : Nat} {δ : Real} {C : Nat}
    {p : L → Real} {c : L → Bool} (positive : ∀ (l : L), @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l))
    (total : @Eq Real (∑ l, p l) (@OfNat.ofNat Real (nat_lit 1) _))
    (falseMass_le : @LE.le Real _ (@ObservationRealLabelConditions.falseMass L _ p c) δ)
    (moments :
      ∀ (j : Nat),
        @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 2) _) j →
          @LE.le Nat _ j k →
            @Eq Real (@ObservationRealLabelConditions.signedMoment L _ p c j) (@OfNat.ofNat Real (nat_lit 0) _))
    (nextMoment :
      @Ne Real
        (@ObservationRealLabelConditions.signedMoment L _ p c
          (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
        (@OfNat.ofNat Real (nat_lit 0) _))
    (cardLower : @LE.le Nat _ k (@Fintype.card L _))
    (cardUpper :
      @LE.le Real _ (@Nat.cast Real _ (@Fintype.card L _))
        (@HDiv.hDiv Real Real Real _
          (@HMul.hMul Real Real Real _ (@Nat.cast Real _ C)
            (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _)))
          (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _)))) :
    @ObservationRealLabelConditions.LabelConditions L _ k δ C p c
structure Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate {I J L : Type} [Fintype I] [Fintype J]
  [Fintype L] (n k : Nat) (H : Matrix I J ObservationCodedOperators.Bit) (p : L → Real) (c : L → Bool) : Prop
number of parameters: 11
parents:
  Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate.toRealFourLabCertificate : @ObservationRealLabelQuantum.RealFourLabCertificate
    I J L _ _ _ k
    (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
      (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
        (@OfNat.ofNat Nat (nat_lit 2) _)))
    (@OfNat.ofNat Nat (nat_lit 131072) _) H p c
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
constructor:
  Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate.mk {I J L : Type} [Fintype I] [Fintype J]
    [Fintype L] {n k : Nat} {H : Matrix I J ObservationCodedOperators.Bit} {p : L → Real} {c : L → Bool}
    (toRealFourLabCertificate :
      @ObservationRealLabelQuantum.RealFourLabCertificate I J L _ _ _ k
        (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
            (@OfNat.ofNat Nat (nat_lit 2) _)))
        (@OfNat.ofNat Nat (nat_lit 131072) _) H p c)
    (terminalBits : @Eq Nat (@Fintype.card I _) n)
    (codeWeight :
      @LE.le Real _ (@ObservationCodeExistence.totalWeight I J _ _ H)
        (@HAdd.hAdd Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
          (@HPow.hPow Real Nat Real _
            (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 81) _) (@OfNat.ofNat Real (nat_lit 128) _)) n)))
    (helperCPolynomial :
      @LE.le Nat _ (@Fintype.card (Prod L (ObservationCodedOperators.Helper J)) _)
        (@HMul.hMul Nat Nat Nat _
          (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 131072) _)
            (@HPow.hPow Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 3) _)))
          (@HPow.hPow Nat Nat Nat _ (@Fintype.card (ObservationCodedOperators.Bits I) _)
            (@OfNat.ofNat Nat (nat_lit 12) _))))
    (lowConverseExponential :
      ∀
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
                  (BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I))) _ _
                  _ _)
                (BellCompletion.Mat (ObservationRealLabelQuantum.CutSource I J L))
                (fun x =>
                  BellCompletion.Mat (Prod (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)))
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
                  (@OfNat.ofNat Nat (nat_lit 2) _))))) :
    @ObservationFourLabPolynomial.OptimizedFourLabCertificate I J L _ _ _ n k H p c
field notation resolution order:
  Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate, Extensions.ObservationRealLabelQuantum.RealFourLabCertificate
Extensions.ObservationFourLabPolynomial.exists_fourLab_polynomial_separation (n k : Nat)
  (hn : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 1) _) n) (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 3) _) k) :
  ∃ ℓ H p c,
    @ObservationFourLabPolynomial.OptimizedFourLabCertificate (Fin n)
      (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n)) (Fin ℓ) _ _ _ n k H p c
Extensions.ObservationChebyshevCutoff.cutoff_eval_bounds {h : Nat} {a x : Real}
  (hh : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 1) _) h) (ha : @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) a)
  (hx0 : @LE.le Real _ (@OfNat.ofNat Real (nat_lit 0) _) x) (hxa : @LE.le Real _ x a) :
  And
    (@LE.le Real _ (@OfNat.ofNat Real (nat_lit 0) _)
      (@Polynomial.eval Real _ x (ObservationChebyshevCutoff.cutoff h a)))
    (And
      (@LE.le Real _ (@Polynomial.eval Real _ x (ObservationChebyshevCutoff.cutoff h a))
        (@OfNat.ofNat Real (nat_lit 1) _))
      (@LE.le Real _
        (@HMul.hMul Real Real Real _ x
          (@HPow.hPow Real Nat Real _ (@Polynomial.eval Real _ x (ObservationChebyshevCutoff.cutoff h a))
            (@OfNat.ofNat Nat (nat_lit 2) _)))
        (@HDiv.hDiv Real Real Real _ a
          (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ h) (@OfNat.ofNat Nat (nat_lit 2) _)))))
Extensions.ObservationLabelLowerBound.label_count_lower_bound {L : Type} [Fintype L] {k : Nat} {δ : Real} {p : L → Real}
  {c : L → Bool} (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 3) _) k)
  (hδ : @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) δ)
  (hδmax :
    @LE.le Real _ δ (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _) (@OfNat.ofNat Real (nat_lit 4) _)))
  (hfamily : @ObservationLabelAdmissible.MomentFamily L _ k δ p c) :
  @LE.le Real _
    (@HDiv.hDiv Real Real Real _ (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
      (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 2048) _)
        (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))
    (@Nat.cast Real _ (@Fintype.card L _))
Extensions.ObservationLabelOptimality.exists_minimum_count_bounds (k : Nat) (δ : Real)
  (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 3) _) k) (hδ : @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) δ)
  (hδmax :
    @LE.le Real _ δ (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _) (@OfNat.ofNat Real (nat_lit 4) _))) :
  ∃ ℓ,
    And (ObservationLabelAdmissible.FeasibleCount k δ ℓ)
      (And (∀ (m : Nat), ObservationLabelAdmissible.FeasibleCount k δ m → @LE.le Nat _ ℓ m)
        (And
          (@LE.le Real _
            (@HDiv.hDiv Real Real Real _
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
              (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 2048) _)
                (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))
            (@Nat.cast Real _ ℓ))
          (@LE.le Real _ (@Nat.cast Real _ ℓ)
            (@HDiv.hDiv Real Real Real _
              (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 131072) _)
                (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _)))
              (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))))
Extensions.ObservationLabelOptimality.exists_exact_minimum_count_bounds (k : Nat) (δ : Real)
  (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 3) _) k) (hδ : @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) δ)
  (hδmax :
    @LE.le Real _ δ (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _) (@OfNat.ofNat Real (nat_lit 4) _))) :
  ∃ ℓ,
    And (ObservationLabelAdmissible.ExactFeasibleCount k δ ℓ)
      (And (∀ (m : Nat), ObservationLabelAdmissible.ExactFeasibleCount k δ m → @LE.le Nat _ ℓ m)
        (And
          (@LE.le Real _
            (@HDiv.hDiv Real Real Real _
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
              (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 2048) _)
                (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))
            (@Nat.cast Real _ ℓ))
          (@LE.le Real _ (@Nat.cast Real _ ℓ)
            (@HDiv.hDiv Real Real Real _
              (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 131072) _)
                (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _)))
              (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))))
Extensions.ObservationLabelOptimality.exists_fourLab_with_matching_label_bounds (n k : Nat)
  (hn : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 1) _) n) (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 3) _) k) :
  ∃ ℓ H p c,
    And
      (@ObservationFourLabPolynomial.OptimizedFourLabCertificate (Fin n)
        (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n)) (Fin ℓ) _ _ _ n k H p c)
      (And
        (@LE.le Real _
          (@HDiv.hDiv Real Real Real _
            (@HMul.hMul Real Real Real _
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
              (@HPow.hPow Real Nat Real _ (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) n)
                (@OfNat.ofNat Nat (nat_lit 4) _)))
            (@OfNat.ofNat Real (nat_lit 2048) _))
          (@Nat.cast Real _ ℓ))
        (@LE.le Real _
          (@HDiv.hDiv Real Real Real _
            (@HMul.hMul Real Real Real _
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
              (@HPow.hPow Real Nat Real _ (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) n)
                (@OfNat.ofNat Nat (nat_lit 12) _)))
            (@OfNat.ofNat Real (nat_lit 2048) _))
          (@Nat.cast Real _
            (@Fintype.card
              (Prod (Fin ℓ)
                (ObservationCodedOperators.Helper (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))))
              _))))
Extensions.ObservationLabelOptimality.helper_dimension_lower_bound {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {k : Nat} {p : L → Real} {c : L → Bool} (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 3) _) k)
  (hd :
    @LE.le Real _ (@OfNat.ofNat Real (nat_lit 2) _)
      (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _)))
  (hJ : @Eq Nat (@Fintype.card J _) (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) (@Fintype.card I _)))
  (hfamily :
    @ObservationLabelAdmissible.MomentFamily L _ k
      (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
        (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
          (@OfNat.ofNat Nat (nat_lit 2) _)))
      p c) :
  @LE.le Real _
    (@HDiv.hDiv Real Real Real _
      (@HMul.hMul Real Real Real _ (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
        (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ (@Fintype.card (ObservationCodedOperators.Bits I) _))
          (@OfNat.ofNat Nat (nat_lit 12) _)))
      (@OfNat.ofNat Real (nat_lit 2048) _))
    (@Nat.cast Real _ (@Fintype.card (Prod L (ObservationCodedOperators.Helper J)) _))
Extensions.ObservationLabelOptimality.operational_label_count_lower {L : Type} [Fintype L] {k : Nat} {d : Real}
  {p : L → Real} {c : L → Bool} (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 3) _) k)
  (hd : @LE.le Real _ (@OfNat.ofNat Real (nat_lit 2) _) d)
  (hfamily :
    @ObservationLabelAdmissible.MomentFamily L _ k
      (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _)
        (@HPow.hPow Real Nat Real _ d (@OfNat.ofNat Nat (nat_lit 2) _)))
      p c) :
  @LE.le Real _
    (@HDiv.hDiv Real Real Real _
      (@HMul.hMul Real Real Real _ (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
        (@HPow.hPow Real Nat Real _ d (@OfNat.ofNat Nat (nat_lit 4) _)))
      (@OfNat.ofNat Real (nat_lit 2048) _))
    (@Nat.cast Real _ (@Fintype.card L _))
def Extensions.ObservationMomentNecessity.FourFrameBlindThrough : {I J L : Type} →
  [Fintype I] →
    [Fintype J] → [Fintype L] → Nat → Matrix I J ObservationCodedOperators.Bit → (L → Real) → (L → Bool) → Prop :=
fun {I J L} [Fintype I] [Fintype J] [Fintype L] k H p c =>
  ∀ (m : Nat),
    @LE.le Nat _ m k →
      @Eq
        (Matrix
          (ObservationFourContraction.Grouped (Fin m) (ObservationCodedOperators.Bits I)
            (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
            (ObservationCodedOperators.Helper J))
          (ObservationFourContraction.Grouped (Fin m) (ObservationCodedOperators.Bits I)
            (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
            (ObservationCodedOperators.Helper J))
          Complex)
        (@ObservationLocalFrames.fourTwirl (Fin m) (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
          (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _
          (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))
        (@ObservationLocalFrames.fourTwirl (Fin m) (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
          (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _
          (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))
def Extensions.ObservationPhysicalLabelOptimality.PhysicalFeasibleCount : {I J : Type} →
  [Fintype I] → [Fintype J] → Matrix I J ObservationCodedOperators.Bit → Nat → Real → Nat → Prop :=
fun {I J} [Fintype I] [Fintype J] H k δ ℓ =>
  ∃ p c,
    And (∀ (l : Fin ℓ), @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l))
      (And (@Eq Real (∑ l, p l) (@OfNat.ofNat Real (nat_lit 1) _))
        (And (@LE.le Real _ (@ObservationRealLabelConditions.falseMass (Fin ℓ) _ p c) δ)
          (@ObservationMomentNecessity.FourFrameBlindThrough I J (Fin ℓ) _ _ _ k H p c)))
def Extensions.ObservationPhysicalLabelOptimality.ExactPhysicalFeasibleCount : {I J : Type} →
  [Fintype I] → [Fintype J] → Matrix I J ObservationCodedOperators.Bit → Nat → Real → Nat → Prop :=
fun {I J} [Fintype I] [Fintype J] H k δ ℓ =>
  ∃ p c,
    And (∀ (l : Fin ℓ), @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l))
      (And (@Eq Real (∑ l, p l) (@OfNat.ofNat Real (nat_lit 1) _))
        (And (@LE.le Real _ (@ObservationRealLabelConditions.falseMass (Fin ℓ) _ p c) δ)
          (And (@ObservationMomentNecessity.FourFrameBlindThrough I J (Fin ℓ) _ _ _ k H p c)
            (@Ne
              (Matrix
                (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                  (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                  (Prod (Fin ℓ) (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                  (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                  (Prod (Fin ℓ) (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
                Complex)
              (@ObservationLocalFrames.fourTwirl (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                (Prod (Fin ℓ) (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _
                (@ObservationRealLabelQuantum.realHighSource I J (Fin ℓ) _ _ H p c))
              (@ObservationLocalFrames.fourTwirl (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
                (Prod (Fin ℓ) (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _
                (@ObservationRealLabelQuantum.realLowSource I J (Fin ℓ) _ _ H p c))))))
Extensions.ObservationFourFrameReduction.fourTwirl_eq_of_helperView_jointTwirl_eq.{u_1, u_6, u_7, u_8} {M : Type u_1}
  {I : Type u_6} {J : Type u_7} {L : Type u_8} [Fintype M] [Fintype I] [Fintype J] [Fintype L]
  (W V : Matrix (ObservationCodedLabels.LabelCoreIndex I J L) (ObservationCodedLabels.LabelCoreIndex I J L) Complex)
  (h :
    @Eq
      (Matrix (Prod (M → ObservationCodedStates.Retained I J) (M → Prod L (ObservationCodedOperators.Helper J)))
        (Prod (M → ObservationCodedStates.Retained I J) (M → Prod L (ObservationCodedOperators.Helper J))) Complex)
      (@ObservationTensorHaar.jointTwirl M (ObservationCodedStates.Retained I J)
        (Prod L (ObservationCodedOperators.Helper J)) _ _ _ (@ObservationCodedLabels.helperView I J L W))
      (@ObservationTensorHaar.jointTwirl M (ObservationCodedStates.Retained I J)
        (Prod L (ObservationCodedOperators.Helper J)) _ _ _ (@ObservationCodedLabels.helperView I J L V))) :
  @Eq
    (Matrix
      (ObservationFourContraction.Grouped M (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
        (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
      (ObservationFourContraction.Grouped M (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
        (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J))
      Complex)
    (@ObservationLocalFrames.fourTwirl M (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _ W)
    (@ObservationLocalFrames.fourTwirl M (ObservationCodedOperators.Bits I) (ObservationCodedOperators.Bits I)
      (Prod L (ObservationCodedOperators.Helper J)) (ObservationCodedOperators.Helper J) _ _ _ _ _ V)
Extensions.ObservationMomentSufficiency.label_card_ge_order {L : Type} [Fintype L] {k : Nat} {δ : Real} {p : L → Real}
  {c : L → Bool}
  (hδmax :
    @LE.le Real _ δ (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _) (@OfNat.ofNat Real (nat_lit 4) _)))
  (hfamily : @ObservationLabelAdmissible.MomentFamily L _ k δ p c) : @LE.le Nat _ k (@Fintype.card L _)
Extensions.ObservationMomentSufficiency.fourFrameBlindThrough_of_momentFamily {I J L : Type} [Fintype I] [Fintype J]
  [Fintype L] (H : Matrix I J ObservationCodedOperators.Bit) (p : L → Real) (c : L → Bool) {k : Nat} {δ : Real}
  (hδmax :
    @LE.le Real _ δ (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _) (@OfNat.ofNat Real (nat_lit 4) _)))
  (hfamily : @ObservationLabelAdmissible.MomentFamily L _ k δ p c) :
  @ObservationMomentNecessity.FourFrameBlindThrough I J L _ _ _ k H p c
Extensions.ObservationCrossingMomentNecessity.signedMoment_two_three_of_fourTwirl_eq {I J L : Type} [Fintype I]
  [Fintype J] [Fintype L] [Nonempty I] (H : Matrix I J ObservationCodedOperators.Bit)
  (hrank : @Eq Nat (@Matrix.rank I J ObservationCodedOperators.Bit _ _ H) (@Fintype.card I _)) (p : L → Real)
  (c : L → Bool) (hp : ∀ (l : L), @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l))
  (hsum : @Eq Real (∑ l, p l) (@OfNat.ofNat Real (nat_lit 1) _))
  (h4 :
    @Eq
      (Matrix
        (ObservationFourContraction.Grouped (Fin (@OfNat.ofNat Nat (nat_lit 4) _)) (ObservationCodedOperators.Bits I)
          (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
          (ObservationCodedOperators.Helper J))
        (ObservationFourContraction.Grouped (Fin (@OfNat.ofNat Nat (nat_lit 4) _)) (ObservationCodedOperators.Bits I)
          (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
          (ObservationCodedOperators.Helper J))
        Complex)
      (@ObservationLocalFrames.fourTwirl (Fin (@OfNat.ofNat Nat (nat_lit 4) _)) (ObservationCodedOperators.Bits I)
        (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
        (ObservationCodedOperators.Helper J) _ _ _ _ _ (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))
      (@ObservationLocalFrames.fourTwirl (Fin (@OfNat.ofNat Nat (nat_lit 4) _)) (ObservationCodedOperators.Bits I)
        (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
        (ObservationCodedOperators.Helper J) _ _ _ _ _ (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c)))
  (h5 :
    @Eq
      (Matrix
        (ObservationFourContraction.Grouped (Fin (@OfNat.ofNat Nat (nat_lit 5) _)) (ObservationCodedOperators.Bits I)
          (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
          (ObservationCodedOperators.Helper J))
        (ObservationFourContraction.Grouped (Fin (@OfNat.ofNat Nat (nat_lit 5) _)) (ObservationCodedOperators.Bits I)
          (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
          (ObservationCodedOperators.Helper J))
        Complex)
      (@ObservationLocalFrames.fourTwirl (Fin (@OfNat.ofNat Nat (nat_lit 5) _)) (ObservationCodedOperators.Bits I)
        (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
        (ObservationCodedOperators.Helper J) _ _ _ _ _ (@ObservationRealLabelQuantum.realHighSource I J L _ _ H p c))
      (@ObservationLocalFrames.fourTwirl (Fin (@OfNat.ofNat Nat (nat_lit 5) _)) (ObservationCodedOperators.Bits I)
        (ObservationCodedOperators.Bits I) (Prod L (ObservationCodedOperators.Helper J))
        (ObservationCodedOperators.Helper J) _ _ _ _ _ (@ObservationRealLabelQuantum.realLowSource I J L _ _ H p c))) :
  And
    (@Eq Real (@ObservationRealLabelConditions.signedMoment L _ p c (@OfNat.ofNat Nat (nat_lit 2) _))
      (@OfNat.ofNat Real (nat_lit 0) _))
    (@Eq Real (@ObservationRealLabelConditions.signedMoment L _ p c (@OfNat.ofNat Nat (nat_lit 3) _))
      (@OfNat.ofNat Real (nat_lit 0) _))
Extensions.ObservationMomentNecessity.higher_moments_of_blindThrough {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [Nonempty I] (H : Matrix I J ObservationCodedOperators.Bit)
  (hrank : @Eq Nat (@Matrix.rank I J ObservationCodedOperators.Bit _ _ H) (@Fintype.card I _)) (p : L → Real)
  (c : L → Bool) {k : Nat} (hblind : @ObservationMomentNecessity.FourFrameBlindThrough I J L _ _ _ k H p c) (m : Nat) :
  @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) m →
    @LE.le Nat _ m k →
      @Eq Real (@ObservationRealLabelConditions.signedMoment L _ p c m) (@OfNat.ofNat Real (nat_lit 0) _)
Extensions.ObservationPhysicalLabelOptimality.fourFrameBlindThrough_iff_moments {I J L : Type} [Fintype I] [Fintype J]
  [Fintype L] [Nonempty I] (H : Matrix I J ObservationCodedOperators.Bit)
  (hrank : @Eq Nat (@Matrix.rank I J ObservationCodedOperators.Bit _ _ H) (@Fintype.card I _)) (p : L → Real)
  (c : L → Bool) {k : Nat} {δ : Real} (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 5) _) k)
  (hδmax :
    @LE.le Real _ δ (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _) (@OfNat.ofNat Real (nat_lit 4) _)))
  (hp : ∀ (l : L), @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l))
  (htotal : @Eq Real (∑ l, p l) (@OfNat.ofNat Real (nat_lit 1) _))
  (hfalse : @LE.le Real _ (@ObservationRealLabelConditions.falseMass L _ p c) δ) :
  Iff (@ObservationMomentNecessity.FourFrameBlindThrough I J L _ _ _ k H p c)
    (∀ (m : Nat),
      @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 2) _) m →
        @LE.le Nat _ m k →
          @Eq Real (@ObservationRealLabelConditions.signedMoment L _ p c m) (@OfNat.ofNat Real (nat_lit 0) _))
Extensions.ObservationPhysicalLabelOptimality.physical_label_count_lower_bound {I J L : Type} [Fintype I] [Fintype J]
  [Fintype L] [Nonempty I] (H : Matrix I J ObservationCodedOperators.Bit)
  (hrank : @Eq Nat (@Matrix.rank I J ObservationCodedOperators.Bit _ _ H) (@Fintype.card I _)) (p : L → Real)
  (c : L → Bool) {k : Nat} {δ : Real} (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 5) _) k)
  (hδ : @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) δ)
  (hδmax :
    @LE.le Real _ δ (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _) (@OfNat.ofNat Real (nat_lit 4) _)))
  (hp : ∀ (l : L), @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) (p l))
  (htotal : @Eq Real (∑ l, p l) (@OfNat.ofNat Real (nat_lit 1) _))
  (hfalse : @LE.le Real _ (@ObservationRealLabelConditions.falseMass L _ p c) δ)
  (hblind : @ObservationMomentNecessity.FourFrameBlindThrough I J L _ _ _ k H p c) :
  @LE.le Real _
    (@HDiv.hDiv Real Real Real _ (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
      (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 2048) _)
        (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))
    (@Nat.cast Real _ (@Fintype.card L _))
Extensions.ObservationPhysicalLabelOptimality.exists_physical_minimum_count_bounds {I J : Type} [Fintype I] [Fintype J]
  [Nonempty I] (H : Matrix I J ObservationCodedOperators.Bit)
  (hrank : @Eq Nat (@Matrix.rank I J ObservationCodedOperators.Bit _ _ H) (@Fintype.card I _)) (k : Nat) (δ : Real)
  (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 5) _) k) (hδ : @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) δ)
  (hδmax :
    @LE.le Real _ δ (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _) (@OfNat.ofNat Real (nat_lit 4) _))) :
  ∃ ℓ,
    And (@ObservationPhysicalLabelOptimality.PhysicalFeasibleCount I J _ _ H k δ ℓ)
      (And (∀ (m : Nat), @ObservationPhysicalLabelOptimality.PhysicalFeasibleCount I J _ _ H k δ m → @LE.le Nat _ ℓ m)
        (And
          (@LE.le Real _
            (@HDiv.hDiv Real Real Real _
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
              (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 2048) _)
                (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))
            (@Nat.cast Real _ ℓ))
          (@LE.le Real _ (@Nat.cast Real _ ℓ)
            (@HDiv.hDiv Real Real Real _
              (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 131072) _)
                (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _)))
              (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))))
Extensions.ObservationPhysicalLabelOptimality.exists_exact_physical_minimum_count_bounds {I J : Type} [Fintype I]
  [Fintype J] [Nonempty I] (H : Matrix I J ObservationCodedOperators.Bit)
  (hrank : @Eq Nat (@Matrix.rank I J ObservationCodedOperators.Bit _ _ H) (@Fintype.card I _)) (k : Nat) (δ : Real)
  (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 5) _) k) (hδ : @LT.lt Real _ (@OfNat.ofNat Real (nat_lit 0) _) δ)
  (hδmax :
    @LE.le Real _ δ (@HDiv.hDiv Real Real Real _ (@OfNat.ofNat Real (nat_lit 1) _) (@OfNat.ofNat Real (nat_lit 4) _))) :
  ∃ ℓ,
    And (@ObservationPhysicalLabelOptimality.ExactPhysicalFeasibleCount I J _ _ H k δ ℓ)
      (And
        (∀ (m : Nat), @ObservationPhysicalLabelOptimality.ExactPhysicalFeasibleCount I J _ _ H k δ m → @LE.le Nat _ ℓ m)
        (And
          (@LE.le Real _
            (@HDiv.hDiv Real Real Real _
              (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
              (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 2048) _)
                (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))
            (@Nat.cast Real _ ℓ))
          (@LE.le Real _ (@Nat.cast Real _ ℓ)
            (@HDiv.hDiv Real Real Real _
              (@HMul.hMul Real Real Real _ (@OfNat.ofNat Real (nat_lit 131072) _)
                (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _)))
              (@HPow.hPow Real Nat Real _ δ (@OfNat.ofNat Nat (nat_lit 2) _))))))
Extensions.ObservationPhysicalLabelOptimality.exists_fourLab_exact_threshold_with_matching_bounds (n k : Nat)
  (hn : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 1) _) n) (hk : @LE.le Nat _ (@OfNat.ofNat Nat (nat_lit 3) _) k) :
  ∃ ℓ H p c,
    And
      (@ObservationFourLabPolynomial.OptimizedFourLabCertificate (Fin n)
        (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n)) (Fin ℓ) _ _ _ n k H p c)
      (And
        (@ObservationMomentNecessity.FourFrameBlindThrough (Fin n)
          (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n)) (Fin ℓ) _ _ _ k H p c)
        (And
          (@Ne
            (Matrix
              (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                (ObservationCodedOperators.Bits (Fin n)) (ObservationCodedOperators.Bits (Fin n))
                (Prod (Fin ℓ)
                  (ObservationCodedOperators.Helper
                    (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))))
                (ObservationCodedOperators.Helper (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))))
              (ObservationFourContraction.Grouped (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
                (ObservationCodedOperators.Bits (Fin n)) (ObservationCodedOperators.Bits (Fin n))
                (Prod (Fin ℓ)
                  (ObservationCodedOperators.Helper
                    (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))))
                (ObservationCodedOperators.Helper (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))))
              Complex)
            (@ObservationLocalFrames.fourTwirl (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
              (ObservationCodedOperators.Bits (Fin n)) (ObservationCodedOperators.Bits (Fin n))
              (Prod (Fin ℓ)
                (ObservationCodedOperators.Helper (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))))
              (ObservationCodedOperators.Helper (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))) _ _
              _ _ _
              (@ObservationRealLabelQuantum.realHighSource (Fin n)
                (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n)) (Fin ℓ) _ _ H p c))
            (@ObservationLocalFrames.fourTwirl (Fin (@HAdd.hAdd Nat Nat Nat _ k (@OfNat.ofNat Nat (nat_lit 1) _)))
              (ObservationCodedOperators.Bits (Fin n)) (ObservationCodedOperators.Bits (Fin n))
              (Prod (Fin ℓ)
                (ObservationCodedOperators.Helper (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))))
              (ObservationCodedOperators.Helper (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))) _ _
              _ _ _
              (@ObservationRealLabelQuantum.realLowSource (Fin n)
                (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n)) (Fin ℓ) _ _ H p c)))
          (And
            (@LE.le Real _
              (@HDiv.hDiv Real Real Real _
                (@HMul.hMul Real Real Real _
                  (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
                  (@HPow.hPow Real Nat Real _ (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) n)
                    (@OfNat.ofNat Nat (nat_lit 4) _)))
                (@OfNat.ofNat Real (nat_lit 2048) _))
              (@Nat.cast Real _ ℓ))
            (@LE.le Real _
              (@HDiv.hDiv Real Real Real _
                (@HMul.hMul Real Real Real _
                  (@HPow.hPow Real Nat Real _ (@Nat.cast Real _ k) (@OfNat.ofNat Nat (nat_lit 3) _))
                  (@HPow.hPow Real Nat Real _ (@HPow.hPow Real Nat Real _ (@OfNat.ofNat Real (nat_lit 2) _) n)
                    (@OfNat.ofNat Nat (nat_lit 12) _)))
                (@OfNat.ofNat Real (nat_lit 2048) _))
              (@Nat.cast Real _
                (@Fintype.card
                  (Prod (Fin ℓ)
                    (ObservationCodedOperators.Helper
                      (Fin (@HMul.hMul Nat Nat Nat _ (@OfNat.ofNat Nat (nat_lit 4) _) n))))
                  _))))))
```
