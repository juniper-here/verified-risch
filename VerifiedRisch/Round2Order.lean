import VerifiedRisch.Round2Crit
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Orders, multipliers and maximality (milestone 2, step 4d)

For an order `O` (a subalgebra of `L`, finite over a Noetherian domain `A`) and `p ∈ A`:

* `mult O p`: the ring of multipliers `{z | z I ⊆ I}` of the radical `I` of `p O`. It contains
  `O` (`le_mult`) and consists of integral elements (`isIntegral_of_mem_mult`), so Round 2 may
  replace `O` by it.
* `pMax_of_mult_le`: if the multipliers are already in `O`, `O` is `p`-maximal (`round2_crit`).
* `mem_of_pMax`: a `p`-maximal `O` contains every integral element `x` with `D x ∈ O`, when
  `D ∣ pˢ`. With `D` the discriminant of the curve's equation, this is every integral element.
-/

open Polynomial

namespace VerifiedRisch.Round2

variable {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]

/-- `O` is `p`-maximal: no integral element outside `O` is put into `O` by `p`. -/
def PMax (O : Subalgebra A L) (p : A) : Prop :=
  ∀ x : L, IsIntegral A x → algebraMap A L p * x ∈ O → x ∈ O

lemma PMax.pow {O : Subalgebra A L} {p : A} (h : PMax O p) (s : ℕ) :
    ∀ x : L, IsIntegral A x → algebraMap A L (p ^ s) * x ∈ O → x ∈ O := by
  induction s with
  | zero => intro x _ hx; simpa using hx
  | succ s ih =>
    intro x hx hpx
    apply ih x hx
    apply h _ ((isIntegral_algebraMap).mul hx)
    rw [← mul_assoc, ← map_mul, ← pow_succ']
    exact hpx

/-- **A `p`-maximal order contains every integral element that `D ∣ pˢ` puts into it.** -/
theorem mem_of_pMax {O : Subalgebra A L} {p D : A} (h : PMax O p) {s : ℕ} (hD : D ∣ p ^ s)
    {x : L} (hx : IsIntegral A x) (hDx : algebraMap A L D * x ∈ O) : x ∈ O := by
  obtain ⟨c, hc⟩ := hD
  apply h.pow s x hx
  rw [hc, map_mul, mul_comm (algebraMap A L D), mul_assoc]
  exact O.mul_mem (O.algebraMap_mem c) hDx

/-- The ring of multipliers of the radical of `p O`. -/
def mult (O : Subalgebra A L) (p : A) : Subalgebra A L where
  carrier := {z | ∀ i ∈ rad O p, ∃ u ∈ rad O p, (u : L) = z * i}
  mul_mem' {a b} ha hb i hi := by
    obtain ⟨u, hu, hu'⟩ := hb i hi
    obtain ⟨v, hv, hv'⟩ := ha u hu
    exact ⟨v, hv, by rw [hv', hu', mul_assoc]⟩
  add_mem' {a b} ha hb i hi := by
    obtain ⟨u, hu, hu'⟩ := ha i hi
    obtain ⟨v, hv, hv'⟩ := hb i hi
    exact ⟨u + v, Ideal.add_mem _ hu hv, by rw [Subalgebra.coe_add, hu', hv', add_mul]⟩
  algebraMap_mem' c i hi :=
    ⟨algebraMap A O c * i, Ideal.mul_mem_left _ _ hi, by simp⟩

lemma le_mult (O : Subalgebra A L) (p : A) : O ≤ mult O p := fun z hz i hi ↦
  ⟨⟨z, hz⟩ * i, Ideal.mul_mem_left _ _ hi, rfl⟩

lemma algebraMap_mem_rad (O : Subalgebra A L) (p : A) : algebraMap A O p ∈ rad O p :=
  Ideal.le_radical (Ideal.subset_span rfl)

/-- A multiplier is in `(1/p) O`. -/
lemma mul_mem_of_mem_mult {O : Subalgebra A L} {p : A} {z : L} (hz : z ∈ mult O p) :
    algebraMap A L p * z ∈ O := by
  obtain ⟨u, _, hu⟩ := hz _ (algebraMap_mem_rad O p)
  have : algebraMap A L p * z = u := by rw [hu, mul_comm]; simp
  rw [this]
  exact u.2

variable [IsNoetherianRing A]

/-- `isIntegral_of_smul_mem_submodule` without `IsDomain`: a vector `a ∈ N` that no nonzero
scalar kills makes the action faithful. -/
theorem isIntegral_of_smul_mem_submodule_of_faithful {R B M : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    (N : Submodule R M) (hN' : N.FG) (a : M) (ha : a ∈ N) (hfa : ∀ s : B, s • a = 0 → s = 0)
    (x : B) (hx : ∀ n ∈ N, x • n ∈ N) : IsIntegral R x := by
  let A' : Subalgebra R B :=
    { carrier := { x | ∀ n ∈ N, x • n ∈ N }
      mul_mem' := fun {a b} ha hb n hn => smul_smul a b n ▸ ha _ (hb _ hn)
      one_mem' := fun n hn => (one_smul B n).symm ▸ hn
      add_mem' := fun {a b} ha hb n hn => (add_smul a b n).symm ▸ N.add_mem (ha _ hn) (hb _ hn)
      zero_mem' := fun n _hn => (zero_smul B n).symm ▸ N.zero_mem
      algebraMap_mem' := fun r n hn => (algebraMap_smul B r n).symm ▸ N.smul_mem r hn }
  let f : A' →ₐ[R] Module.End R N :=
    AlgHom.ofLinearMap
      { toFun := fun x => (DistribSMul.toLinearMap R M x).restrict x.prop
        map_add' := by intro x y; ext; exact add_smul _ _ _
        map_smul' := by intro r s; ext; apply smul_assoc }
      (by ext; apply one_smul)
      (by intro x y; ext; apply mul_smul)
  have : Function.Injective f := by
    change Function.Injective f.toLinearMap
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro s hs
    have : s.1 • a = 0 := congr_arg Subtype.val (LinearMap.congr_fun hs ⟨a, ha⟩)
    exact Subtype.ext (hfa _ this)
  change IsIntegral R (A'.val ⟨x, hx⟩)
  rw [isIntegral_algHom_iff A'.val Subtype.val_injective, ← isIntegral_algHom_iff f this]
  have : Module.Finite R N := by rwa [Module.Finite.iff_fg]
  apply Algebra.IsIntegral.isIntegral

/-- **Multipliers are integral** (`p ≠ 0` in `L`, `O` finite over `A`). -/
theorem isIntegral_of_mem_mult (O : Subalgebra A L) [Module.Finite A O] {p : A}
    (hp : IsUnit (algebraMap A L p)) {z : L} (hz : z ∈ mult O p) : IsIntegral A z := by
  let N : Submodule A L := ((rad O p).restrictScalars A).map O.val.toLinearMap
  have hpN : (algebraMap A L p) ∈ N := ⟨algebraMap A O p, algebraMap_mem_rad O p, rfl⟩
  have hN' : N.FG := (IsNoetherian.noetherian _).map _
  refine isIntegral_of_smul_mem_submodule_of_faithful N hN' _ hpN
    (fun s hs ↦ hp.mul_left_eq_zero.1 (by simpa [smul_eq_mul] using hs)) z ?_
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨u, hu, hu'⟩ := hz i hi
  exact ⟨u, hu, hu'⟩

/-- **When the multipliers are in `O`, `O` is `p`-maximal.** -/
theorem pMax_of_mult_le (O : Subalgebra A L) [Module.Finite A O] (hO : ∀ x ∈ O, IsIntegral A x)
    (p : A) (h : mult O p ≤ O) : PMax O p := by
  have : IsNoetherian A O := inferInstance
  have : IsNoetherianRing O := isNoetherian_of_tower A inferInstance
  exact fun x hx hpx ↦ round2_crit O hO p (fun z _ hz ↦ h hz) x hx hpx

end VerifiedRisch.Round2
