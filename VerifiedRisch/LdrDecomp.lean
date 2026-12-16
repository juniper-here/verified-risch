import VerifiedRisch.KtFacts
import VerifiedRisch.KtRows

/-!
# Splitting the inputs of the log-derivative test (DESIGN D7)

Each input `x ∈ K(t)` is written `x = u / S + v / tᵏ` with `deg u < deg S`; at an exponential
level `t ∤ S`, at a primitive one `k = 0` (`ldrSplit`). Over a common denominator
`D = Π Sᵢ` and the largest power `t^K`, every input reads `xᵢ = Bᵢ / D + Lᵢ / t^K` with
`deg Bᵢ < deg D` (`ldrDecomp`, `ldrDecomp_spec`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- `x = u / S + v / tᵏ`: returns `(u, v, k, S)`. -/
def ldrSplit (exp : Bool) (x : GFrac α) : GPoly α × GPoly α × ℕ × GPoly α :=
  let q := normFrac O x
  if exp then GPoly.expSplit O q.1 q.2
  else ((GPoly.divMod O q.1 q.2).2, (GPoly.divMod O q.1 q.2).1, 0, q.2)

/-- `(D, [Bᵢ], [Lᵢ], K)` with `xᵢ = Bᵢ / D + Lᵢ / t^K`. -/
def ldrDecomp (exp : Bool) (xs : List (GFrac α)) :
    GPoly α × List (GPoly α) × List (GPoly α) × ℕ :=
  let sps := xs.map (ldrSplit O exp)
  let cd := comDen O (sps.map fun s ↦ (s.1, s.2.2.2))
  let K := (sps.map fun s ↦ s.2.2.1).foldr max 0
  (cd.1, cd.2, sps.map fun s ↦ GPoly.mul O s.2.1 (GPoly.monomial O (K - s.2.2.1) O.one), K)

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)

lemma ldrSplit_spec (exp : Bool) (x : GFrac α) :
    GFrac.sem M x = φ (tp (ldrSplit O exp x).1) / φ (tp (ldrSplit O exp x).2.2.2) +
        φ (tp (ldrSplit O exp x).2.1) / φ (X ^ (ldrSplit O exp x).2.2.1) ∧
      tp (ldrSplit O exp x).2.2.2 ≠ 0 ∧
      (tp (ldrSplit O exp x).1).degree < (tp (ldrSplit O exp x).2.2.2).degree ∧
      (exp = true → ¬X ∣ tp (ldrSplit O exp x).2.2.2) ∧
      (exp = false → (ldrSplit O exp x).2.2.1 = 0) := by
  obtain ⟨hq, hmon, -⟩ := normFrac_spec M x
  unfold ldrSplit
  generalize normFrac O x = q at hq hmon ⊢
  have hD : tp q.2 ≠ 0 := hmon.ne_zero
  have hφD : φ (tp q.2) ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hx : GFrac.sem M x = φ (tp q.1) / φ (tp q.2) := hq.symm
  cases exp
  · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, map_one, div_one]
    refine ⟨?_, hD, GPoly.divMod_degree_lt M _ _ hD, by simp, by simp⟩
    have hdm := GPoly.divMod_spec M q.1 q.2
    rw [hx]
    conv_lhs => rw [hdm]
    simp only [map_add, map_mul]; field_simp; ring
  · simp only [↓reduceIte]
    obtain ⟨hA, hDk, hnX⟩ := GPoly.expSplit_spec M q.1 q.2 hD
    have hS : tp (GPoly.expSplit O q.1 q.2).2.2.2 ≠ 0 := fun h ↦ hD (by rw [hDk, h, mul_zero])
    refine ⟨?_, hS, ?_, fun _ ↦ hnX, by simp⟩
    · have hφS := RatFunc.algebraMap_ne_zero hS
      have hφX : φ (X ^ (GPoly.expSplit O q.1 q.2).2.2.1) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
      rw [hx]
      conv_lhs => rw [← hA, hDk]
      simp only [map_add, map_mul]; field_simp
    · exact GPoly.divMod_degree_lt M _ (GPoly.splitX O q.2).2 hS

lemma comDen_degree (bs : List (GFrac α)) (hd : ∀ b ∈ bs, tp b.2 ≠ 0)
    (hdeg : ∀ b ∈ bs, (tp b.1).degree < (tp b.2).degree) :
    ∀ G ∈ (comDen O bs).2, (tp G).degree < (tp (comDen O bs).1).degree := by
  induction bs with
  | nil => simp [comDen]
  | cons b bs ih =>
    have hH := (comDen_spec M bs fun c hc ↦ hd c (List.mem_cons_of_mem _ hc)).1
    have hb := hd b List.mem_cons_self
    obtain ⟨hg0, hu, hv⟩ := comDen_step M b.2 (comDen O bs).1 hb
    have hu0 : tp (GPoly.div O (comDen O bs).1 (GPoly.gcd O b.2 (comDen O bs).1)) ≠ 0 :=
      fun h ↦ hH (by rw [hu, h, zero_mul])
    have hv0 : tp (GPoly.div O b.2 (GPoly.gcd O b.2 (comDen O bs).1)) ≠ 0 :=
      fun h ↦ hb (by rw [hv, h, zero_mul])
    intro G hG
    simp only [comDen, List.mem_cons, List.mem_map] at hG
    simp only [comDen, GPoly.toPoly_mul]
    rcases hG with rfl | ⟨G', hG', rfl⟩
    · rw [GPoly.toPoly_mul, degree_mul, degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hu0) (hdeg b List.mem_cons_self)
    · have e : tp b.2 * tp (GPoly.div O (comDen O bs).1 (GPoly.gcd O b.2 (comDen O bs).1)) =
          tp (GPoly.div O b.2 (GPoly.gcd O b.2 (comDen O bs).1)) * tp (comDen O bs).1 := by
        rw [hu]; conv_lhs => rw [hv]
        ring
      rw [GPoly.toPoly_mul, e, degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hv0)
        (ih (fun c hc ↦ hd c (List.mem_cons_of_mem _ hc))
          (fun c hc ↦ hdeg c (List.mem_cons_of_mem _ hc)) G' hG')

lemma comDen_not_X_dvd (bs : List (GFrac α)) (h : ∀ b ∈ bs, ¬X ∣ tp b.2) :
    ¬X ∣ tp (comDen O bs).1 := by
  induction bs with
  | nil => simp [comDen, M.sem_one, X_dvd_iff]
  | cons b bs ih =>
    have hb : tp b.2 ≠ 0 := fun h0 ↦ h b List.mem_cons_self (h0 ▸ dvd_zero X)
    obtain ⟨-, hu, -⟩ := comDen_step M b.2 (comDen O bs).1 hb
    simp only [comDen, GPoly.toPoly_mul]
    intro hX
    rcases (prime_X (R := K)).dvd_or_dvd hX with h1 | h1
    · exact h b List.mem_cons_self h1
    · exact ih (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)) (hu ▸ h1.mul_right _)

lemma foldr_max_eq_zero (l : List ℕ) (h : ∀ k ∈ l, k = 0) : l.foldr max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, h a List.mem_cons_self, ih fun k hk ↦ h k (List.mem_cons_of_mem _ hk)]
    rfl

/-- **The decomposition is correct.** -/
theorem ldrDecomp_spec (exp : Bool) (xs : List (GFrac α)) :
    tp (ldrDecomp O exp xs).1 ≠ 0 ∧ (ldrDecomp O exp xs).2.1.length = xs.length ∧
      (ldrDecomp O exp xs).2.2.1.length = xs.length ∧
      (∀ B ∈ (ldrDecomp O exp xs).2.1, (tp B).degree < (tp (ldrDecomp O exp xs).1).degree) ∧
      (exp = true → ¬X ∣ tp (ldrDecomp O exp xs).1) ∧
      (exp = false → (ldrDecomp O exp xs).2.2.2 = 0) ∧
      ∀ i, (xs.map (GFrac.sem M)).getD i 0 =
        φ (tp ((ldrDecomp O exp xs).2.1.getD i [])) / φ (tp (ldrDecomp O exp xs).1) +
          φ (tp ((ldrDecomp O exp xs).2.2.1.getD i [])) / φ (X ^ (ldrDecomp O exp xs).2.2.2) := by
  set sps := xs.map (ldrSplit O exp) with hsps
  set bs := sps.map fun s ↦ (s.1, s.2.2.2) with hbs
  set Kx := (sps.map fun s ↦ s.2.2.1).foldr max 0 with hKx
  have hspec : ∀ s ∈ sps, ∃ x, s = ldrSplit O exp x := fun s hs ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs; exact ⟨x, rfl⟩
  have hd : ∀ b ∈ bs, tp b.2 ≠ 0 := fun b hb ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    obtain ⟨x, rfl⟩ := hspec s hs
    exact (ldrSplit_spec M exp x).2.1
  obtain ⟨hH, hlen, hm⟩ := comDen_spec M bs hd
  have hdec : ldrDecomp O exp xs = ((comDen O bs).1, (comDen O bs).2,
      sps.map fun s ↦ GPoly.mul O s.2.1 (GPoly.monomial O (Kx - s.2.2.1) O.one), Kx) := rfl
  rw [hdec]
  have hlb : bs.length = xs.length := by simp [hbs, hsps]
  refine ⟨hH, by rw [hlen, hlb], by simp [hsps], ?_, ?_, ?_, ?_⟩
  · refine comDen_degree M bs hd fun b hb ↦ ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    obtain ⟨x, rfl⟩ := hspec s hs
    exact (ldrSplit_spec M exp x).2.2.1
  · intro he
    refine comDen_not_X_dvd M bs fun b hb ↦ ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    obtain ⟨x, rfl⟩ := hspec s hs
    exact (ldrSplit_spec M exp x).2.2.2.1 he
  · intro he
    refine foldr_max_eq_zero _ fun k hk ↦ ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hk
    obtain ⟨x, rfl⟩ := hspec s hs
    exact (ldrSplit_spec M exp x).2.2.2.2 he
  · intro i
    by_cases hi : i < xs.length
    · have hib : i < bs.length := hlb ▸ hi
      have hic : i < (comDen O bs).2.length := hlen ▸ hib
      have e1 := congrArg (fun l ↦ l.getD i 0) hm
      rw [List.getD_eq_getElem _ _ (by simpa using hib), List.getD_eq_getElem _ _ (by simpa using hic),
        List.getElem_map] at e1
      simp only [List.getElem_map] at e1
      have hsp : i < sps.length := by simpa [hsps] using hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hic,
        List.getD_eq_getElem _ _ (by simpa using hsp), List.getElem_map, List.getElem_map]
      dsimp only
      rw [← e1]
      have hk : xs[i] ∈ xs := List.getElem_mem hi
      have hsx : sps[i] = ldrSplit O exp xs[i] := by simp [hsps]
      rw [hsx]
      obtain ⟨hx, -⟩ := ldrSplit_spec M exp xs[i]
      have hle : (ldrSplit O exp xs[i]).2.2.1 ≤ Kx :=
        le_foldr_max' _ 0 _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨xs[i], hk, rfl⟩, rfl⟩)
      rw [hx, GFrac.sem]
      congr 1
      · simp [hbs, hsps]
      rw [GPoly.toPoly_mul, GPoly.toPoly_monomial, M.sem_one, C_1, one_mul, map_mul]
      have : φ (X ^ (Kx - (ldrSplit O exp xs[i]).2.2.1)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
      have hK : φ (X ^ Kx) = φ (X ^ (Kx - (ldrSplit O exp xs[i]).2.2.1)) *
          φ (X ^ (ldrSplit O exp xs[i]).2.2.1) := by
        rw [← map_mul, ← pow_add, Nat.sub_add_cancel hle]
      have h2 : φ (X ^ (ldrSplit O exp xs[i]).2.2.1) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
      rw [hK]; field_simp
    · have h1 : xs.length ≤ i := not_lt.mp hi
      rw [List.getD_eq_default _ _ (by simpa using h1),
        List.getD_eq_default _ _ (by rw [hlen, hlb]; exact h1),
        List.getD_eq_default _ _ (by simpa [hsps] using h1)]
      simp

end VerifiedRisch
