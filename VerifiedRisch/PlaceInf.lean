import VerifiedRisch.PlaceOfVal
import VerifiedRisch.R2PlacesX
import VerifiedRisch.R2RbarDef
import VerifiedRisch.R2BoundInf

/-!
# The places at infinity, from the residue algebra

A surjective homomorphism `ρ : O_∞ → k` with `ρ(1/t) = 0`, from the ring of functions integral at infinity to a field, is the residue map
of a place over infinity: `placeOfRes ρ` is its prime ideal, and `placeInf` the place with its orders and leading coefficients.
-/

open Polynomial Differential IsDedekindDomain WithZero

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L]
  [IsScalarTower K K[X] L]

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "ιB" => algebraMap (integralClosure K[X] (AtInf L)) (AtInf L)
local notation "aX" => algebraMap K[X] (integralClosure K[X] (AtInf L)) X

/-- An element integral over `K[1/t]` is integral at infinity. -/
noncomputable def biO : BI →+* oInf K L where
  toFun b := ⟨ofInf (ιB b), intInf_of_isIntegral b.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma biO_aX : biO (K := K) (L := L) aX = zO K L := rfl

variable [IsDedekindDomain (integralClosure K[X] (AtInf L))] [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]

variable {k : Type*} [Field k] [Algebra K k] (ρ : oInf K L →ₐ[K] k)

/-- The place of a residue field. -/
noncomputable def placeOfRes (hz : ρ (zO K L) = 0) : HeightOneSpectrum BI where
  asIdeal := RingHom.ker ((ρ : oInf K L →+* k).comp biO)
  isPrime := RingHom.ker_isPrime _
  ne_bot := fun h ↦ aX_ne_zero (K := K) (F := AtInf L) (by
    rw [← Ideal.mem_bot, ← h, RingHom.mem_ker]; exact hz)

variable {ρ} (hz : ρ (zO K L) = 0)

lemma mem_placeOfRes {b : BI} : b ∈ (placeOfRes ρ hz).asIdeal ↔ ρ (biO b) = 0 := Iff.rfl

/-- The valuation of the place, on `L`. -/
noncomputable def valOfRes : Valuation L ℤᵐ⁰ := (placeOfRes ρ hz).valuation (AtInf L)

/-- The elements of the valuation ring are fractions with a denominator outside the place. -/
lemma exists_frac {x : L} (hx : valOfRes hz x ≤ 1) :
    ∃ n d : BI, ρ (biO d) ≠ 0 ∧ x * (biO d : L) = (biO n : L) := by
  obtain ⟨n, ⟨d, hd⟩, h⟩ := (placeOfRes ρ hz).exists_primeCompl_mul_eq_of_integer (toInf x) hx
  exact ⟨n, d, fun h0 ↦ hd ((mem_placeOfRes hz).2 h0), h⟩

open Classical in
variable (ρ) in
/-- The residue map: `ρ(n)/ρ(d)` for `x = n/d`. -/
noncomputable def resOfRes (x : L) : k :=
  if h : ∃ n d : oInf K L, ρ d ≠ 0 ∧ x * (d : L) = (n : L) then ρ h.choose / ρ h.choose_spec.choose else 0

omit [IsDedekindDomain BI] [IsFractionRing BI (AtInf L)] in
lemma resOfRes_eq {x : L} {n d : oInf K L} (hd : ρ d ≠ 0) (h : x * (d : L) = (n : L)) : resOfRes ρ x = ρ n / ρ d := by
  have hex : ∃ n d : oInf K L, ρ d ≠ 0 ∧ x * (d : L) = (n : L) := ⟨n, d, hd, h⟩
  rw [resOfRes, dite_eq_left hex]
  obtain ⟨hd', h'⟩ := hex.choose_spec.choose_spec
  rw [div_eq_div_iff hd' hd, ← map_mul, ← map_mul]
  congr 1
  ext
  push_cast
  linear_combination (hex.choose_spec.choose : L) * h - (d : L) * h'

lemma val_biO (b : BI) : valOfRes hz (biO b) ≤ 1 := (placeOfRes ρ hz).valuation_le_one (K := AtInf L) b

lemma val_biO_eq_one {d : BI} (hd : ρ (biO d) ≠ 0) : valOfRes hz (biO d) = 1 :=
  ((placeOfRes ρ hz).valuation_eq_one_iff_notMem (K := AtInf L)).2 fun h ↦ hd ((mem_placeOfRes hz).1 h)

omit [IsDedekindDomain (integralClosure K[X] (AtInf L))] [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)] in
include hz in
/-- `O_∞` lies in the valuation ring, and there the residue map is `ρ`. -/
lemma oInf_frac (x : oInf K L) : ∃ n d : BI, ρ (biO d) ≠ 0 ∧ (x : L) * (biO d : L) = (biO n : L) := by
  obtain ⟨s, hs, h⟩ := x.2
  have hbs : ((biO (algebraMap K[X] BI s) : oInf K L) : L) = zMap K L s := rfl
  refine ⟨⟨toInf (zMap K L s * x), h⟩, algebraMap K[X] BI s, ?_, ?_⟩
  · have : ρ (biO (algebraMap K[X] BI s)) = algebraMap K k (s.coeff 0) := by
      have h0 : ∀ q : K[X], ρ (biO (algebraMap K[X] BI (X * q))) = 0 := fun q ↦ by
        rw [map_mul, map_mul, map_mul, biO_aX, hz, zero_mul]
      have hC : ∀ a : K, ρ (biO (algebraMap K[X] BI (C a))) = algebraMap K k a := fun a ↦ by
        rw [← ρ.commutes a]
        congr 1
        ext
        show zMap K L (C a) = algebraMap K L a
        rw [zMap_C, IsScalarTower.algebraMap_apply K K[X] L]; rfl
      conv_lhs => rw [← X_mul_divX_add s]
      rw [map_add, map_add, map_add, h0, hC, zero_add]
    rw [this]; exact (_root_.map_ne_zero _).2 hs
  · rw [hbs, mul_comm]; rfl

lemma val_oInf (x : oInf K L) : valOfRes hz (x : L) ≤ 1 := by
  obtain ⟨n, d, hd, h⟩ := oInf_frac hz x
  have h1 := congrArg (valOfRes hz) h
  rw [Valuation.map_mul, val_biO_eq_one hz hd, mul_one] at h1
  rw [h1]; exact val_biO hz n

omit [IsDedekindDomain BI] [IsFractionRing BI (AtInf L)] in
lemma resOfRes_oInf (x : oInf K L) : resOfRes ρ (x : L) = ρ x := by
  rw [resOfRes_eq (n := x) (d := 1) (by simp) (by simp)]; simp

/-- An element of `O_∞` vanishes at the place exactly when its residue is `0`. -/
lemma val_oInf_lt_one_iff (x : oInf K L) : valOfRes hz (x : L) < 1 ↔ ρ x = 0 := by
  obtain ⟨n, d, hd, h⟩ := oInf_frac hz x
  have h1 := congrArg (valOfRes hz) h
  rw [Valuation.map_mul, val_biO_eq_one hz hd, mul_one] at h1
  have h2 : ρ x * ρ (biO d) = ρ (biO n) := by rw [← map_mul]; exact congrArg ρ (Subtype.ext h)
  have h3 : valOfRes hz (biO n) < 1 ↔ ρ (biO n) = 0 := (placeOfRes ρ hz).valuation_lt_one_iff_mem (K := AtInf L) n
  rw [h1, h3, ← h2, mul_eq_zero, or_iff_left hd]

/-- **The place over infinity with the residue field `ρ`**, for a level whose derivation has no pole at infinity (`X′ = X c₀` in the
variable `X = 1/t`). `π` is a uniformizer. -/
noncomputable def placeInf [Differential K] [CharZero K] [Differential L] [Module.Finite K[X] (integralClosure K[X] (AtInf L))] {w c0 : K[X]}
    (hD : ∀ p : K[X], (algebraMap K[X] (AtInf L) p)′ = algebraMap K[X] (AtInf L) (implicitDeriv w p)) (hc0 : implicitDeriv w X = X * c0)
    (hρ : Function.Surjective ρ) (π : L) (hπ : valOfRes hz π = exp (-1)) : ValPlace K L k where
  ν := valOfRes hz
  r := resOfRes ρ
  π := π
  const c := val_oInf hz (algebraMap K (oInf K L) c)
  deriv_le x := val_deriv_le (F := AtInf L) w hD c0 hc0 (placeOfRes ρ hz) hz (toInf x)
  r_add x y hx hy := by
    obtain ⟨n, d, hd, h⟩ := exists_frac hz hx
    obtain ⟨n', d', hd', h'⟩ := exists_frac hz hy
    rw [resOfRes_eq hd h, resOfRes_eq hd' h', resOfRes_eq (n := biO n * biO d' + biO n' * biO d) (d := biO d * biO d')
      (by rw [map_mul]; exact mul_ne_zero hd hd') (by push_cast; rw [← h, ← h']; ring), map_mul, map_add, map_mul, map_mul]
    field_simp
  r_mul x y hx hy := by
    obtain ⟨n, d, hd, h⟩ := exists_frac hz hx
    obtain ⟨n', d', hd', h'⟩ := exists_frac hz hy
    rw [resOfRes_eq hd h, resOfRes_eq hd' h', resOfRes_eq (n := biO n * biO n') (d := biO d * biO d')
      (by rw [map_mul]; exact mul_ne_zero hd hd') (by push_cast; rw [← h, ← h']; ring), map_mul, map_mul]
    field_simp
  r_const c := (resOfRes_oInf (algebraMap K (oInf K L) c)).trans (ρ.commutes c)
  r_eq_zero x hx := by
    obtain ⟨n, d, hd, h⟩ := exists_frac hz hx
    have h1 := congrArg (valOfRes hz) h
    rw [Valuation.map_mul, val_biO_eq_one hz hd, mul_one] at h1
    rw [resOfRes_eq hd h, div_eq_zero_iff, or_iff_left hd, h1, ← mem_placeOfRes hz]
    exact ((placeOfRes ρ hz).valuation_lt_one_iff_mem (K := AtInf L) n).symm
  r_surj z := by
    obtain ⟨x, rfl⟩ := hρ z
    exact ⟨x, val_oInf hz x, resOfRes_oInf x⟩
  uni := hπ

end VerifiedRisch.R2
