import RischTragerBronstein.Computable.NFK
import RischTragerBronstein.Algebraic.NumField

/-!
# The two number-field types agree

Our base field `ℚ(θ)` is `NFK.NF f` (RTB's simple extensions of a computable field, at `K = ℚ`);
RTB's curve machinery uses `NFC.NF f`. Both are the coefficient lists in normal form modulo `f`,
and both embed into `AdjoinRoot f`. `nfConv` renormalizes, and is a ring isomorphism.
-/

open Polynomial CPoly

namespace VerifiedRisch

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- `NFK.NF f → NFC.NF f`. -/
def nfkToNfc (x : NFK.NF f) : NFC.NF f := NFC.mk f x.1

/-- `NFC.NF f → NFK.NF f`. -/
def nfcToNfk (x : NFC.NF f) : NFK.NF f := NFK.mk f x.1

lemma toAR_nfkToNfc (x : NFK.NF f) : NFC.toAR f (nfkToNfc f x) = NFK.toAR f x :=
  NFC.toAR_mk f x.1

lemma toAR_nfcToNfk (x : NFC.NF f) : NFK.toAR f (nfcToNfk f x) = NFC.toAR f x :=
  NFK.toAR_mk f x.1

/-- **The two number fields are the same ring.** -/
noncomputable def nfConv : NFK.NF f ≃+* NFC.NF f where
  toFun := nfkToNfc f
  invFun := nfcToNfk f
  left_inv x := NFK.toAR_injective f (by rw [toAR_nfcToNfk, toAR_nfkToNfc])
  right_inv x := NFC.toAR_injective f (by rw [toAR_nfkToNfc, toAR_nfcToNfk])
  map_mul' x y := NFC.toAR_injective f (by
    rw [toAR_nfkToNfc, NFC.toAR_mul, toAR_nfkToNfc, toAR_nfkToNfc, NFK.toAR_mul])
  map_add' x y := NFC.toAR_injective f (by
    rw [toAR_nfkToNfc, NFC.toAR_add, toAR_nfkToNfc, toAR_nfkToNfc, NFK.toAR_add])

lemma nfConv_apply (x : NFK.NF f) : nfConv f x = nfkToNfc f x := rfl

end VerifiedRisch
