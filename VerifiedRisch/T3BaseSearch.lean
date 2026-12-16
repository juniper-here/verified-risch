import VerifiedRisch.T3NsSolve
import RischTragerBronstein.Torsion.PrimeCertExist2

/-!
# T3c (12): the base search at one prime

At a prime `p`, with a reduction `R` of the coefficient field, the prime certificate of a global
certificate `T` is searched among `candidates R T B`: base abscissas below `B`, every ordering of
the roots of each fibre over `𝔽_p`, the subset-certificate precision below `B`, and the two linear
certificates computed by `lamOf`/`lsOf`. `baseSearch` returns the first candidate that passes
`primeCheck`.

* `baseSearch_sound`: what it returns passes `primeCheck`;
* `baseSearch_complete`: it returns something whenever a certificate of RTB's reduced shape
  (`redPrimeCert`) passes with abscissas and precision below `B`.

The orderings make the search exponential in the genus (`n!` per fibre); fixing only the first
root of each fibre would do (`n` per fibre), at the price of invariance lemmas for `irrAt`,
`detCheck` and `nsCheck` under reorderings. Speed is not needed yet.
-/

open Polynomial

namespace Curves

open CPoly Sup

section Search

variable {p : ℕ} [Fact p.Prime]

/-- The elements of `𝔽_p`. -/
def zmodList (p : ℕ) : List (ZMod p) := (List.range p).map (↑)

lemma mem_zmodList (a : ZMod p) : a ∈ zmodList p :=
  List.mem_map.2 ⟨a.val, List.mem_range.2 (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩

/-- The roots of the fibre over `x`. -/
def fibRoots (Fp : BPoly (ZMod p)) (x : ZMod p) : List (ZMod p) :=
  (zmodList p).filter fun y ↦ decide (evalB Fp x y = 0)

/-- The candidate root lists of the fibre over `x`: every ordering of every `n` of its roots. -/
def ysCands (Fp : BPoly (ZMod p)) (n : ℕ) (x : ZMod p) : List (List (ZMod p)) :=
  ((fibRoots Fp x).sublistsLen n).flatMap List.permutations

/-- The candidate abscissa lists: `g` residues of integers below `B`. -/
def xsCands (g B : ℕ) : List (List (ZMod p)) :=
  (List.replicate g ((List.range B).map (↑))).sections

variable {K : Type*} [Field K] [DecidableEq K] (R : RedFns p K) (T : GlobalCert K)

/-- The number of base points: `Σ δⱼ + 1 − n`. -/
def baseGenus : ℕ := (∑ j ∈ Finset.range T.n, T.I.δL.getD j 0) + 1 - T.n

/-- The candidate with base points `xs`, roots `ys` and subset precision `irrP`. -/
def certOf (xs : List (ZMod p)) (ys : List (List (ZMod p))) (irrP : ℕ) : PrimeCert p :=
  ⟨T.I.pts.map fun q ↦ (R.red q.1, ⟨q.2.1.N, q.2.1.ys.map (·.map R.red), q.2.1.prec⟩,
      q.2.2.map (·.map R.red)),
    ⟨T.I.infc.N, T.I.infc.ys.map (·.map R.red), T.I.infc.prec⟩, T.I.Linf.map (·.map R.red),
    xs, ys, lamOf xs.length T.n T.I.δL (T.I.Bc.map (redBL R)) xs ys,
    lsOf xs.length T.n (T.I.Bc.map (redBL R)) xs ys, [], 1, [[1]], none, irrP⟩

/-- All candidates at search size `B`. -/
def candidates (B : ℕ) : List (PrimeCert p) :=
  (xsCands (baseGenus T) B).flatMap fun xs ↦
    ((xs.map (ysCands (redBL R T.Fc) T.n)).sections).flatMap fun ys ↦
      (List.range B).map (certOf R T xs ys)

/-- **The base search at one prime.** -/
def baseSearch (B : ℕ) : Option (PrimeCert p) := (candidates R T B).find? (primeCheck R T)

theorem baseSearch_sound {B : ℕ} {P : PrimeCert p} (h : baseSearch R T B = some P) :
    primeCheck R T P = true :=
  List.find?_some h

/-- `primeCheck` sees `lam` and `Ls` only through `nsCheck` and `detCheck`. -/
lemma primeCheck_with (P : PrimeCert p) (h : primeCheck R T P = true)
    (lam : List (List (ZMod p))) (Ls : List (List (List (ZMod p))))
    (hns : nsCheck T.n P.xs.length T.I.δL (T.I.Bc.map (redBL R)) P.xs P.ys lam = true)
    (hdet : detCheck T.n P.xs.length (T.I.Bc.map (redBL R)) P.xs P.ys Ls = true) :
    primeCheck R T { P with lam := lam, Ls := Ls } = true := by
  simp only [primeCheck, Bool.and_eq_true] at h ⊢
  simp only [hns, hdet, and_true]
  tauto

omit [Fact p.Prime] in
lemma mem_replicate_sections {α : Type*} (L : List α) :
    ∀ l : List α, (∀ a ∈ l, a ∈ L) → l ∈ (List.replicate l.length L).sections
  | [], _ => by simp
  | a :: l, h => by
    rw [List.length_cons, List.replicate_succ, List.mem_sections, List.forall₂_cons]
    exact ⟨h a List.mem_cons_self, List.mem_sections.1
      (mem_replicate_sections L l fun b hb ↦ h b (List.mem_cons_of_mem a hb))⟩

/-- A duplicate-free list of `n` roots of the fibre is a candidate. -/
lemma mem_ysCands {Fp : BPoly (ZMod p)} {n : ℕ} {x : ZMod p} {l : List (ZMod p)}
    (hl : l.length = n) (hnd : l.Nodup) (hr : ∀ y ∈ l, evalB Fp x y = 0) :
    l ∈ ysCands Fp n x := by
  have hsub : l ⊆ fibRoots Fp x := fun y hy ↦
    List.mem_filter.2 ⟨mem_zmodList y, decide_eq_true (hr y hy)⟩
  obtain ⟨s, hs, hsl⟩ := hnd.subperm hsub
  refine List.mem_flatMap.2 ⟨s, List.mem_sublistsLen.2 ⟨hsl, by rw [hs.length_eq, hl]⟩, ?_⟩
  exact List.mem_permutations.2 hs.symm

/-- Root lists that are candidates fibre by fibre are a candidate. -/
lemma mem_ys_sections {Fp : BPoly (ZMod p)} {n : ℕ} (xs : List (ZMod p))
    (ys : List (List (ZMod p))) (hlen : ys.length = xs.length)
    (h : ∀ i < xs.length, ys.getD i [] ∈ ysCands Fp n (xs.getD i 0)) :
    ys ∈ (xs.map (ysCands Fp n)).sections := by
  rw [List.mem_sections, List.forall₂_iff_get]
  refine ⟨by rw [hlen, List.length_map], fun i h1 h2 ↦ ?_⟩
  have hi : i < xs.length := by rw [← hlen]; exact h1
  have := h i hi
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hi] at this
  simpa using this

/-- **Completeness at one prime**: if a certificate of RTB's reduced shape passes, with abscissas
residues of integers below `B` and subset precision below `B`, the search finds one. -/
theorem baseSearch_complete {B : ℕ} (P : PrimeCert p) (h : primeCheck R T P = true)
    (hP : P = { certOf R T P.xs P.ys P.irrP with lam := P.lam, Ls := P.Ls })
    (hx : ∀ x ∈ P.xs, ∃ m < B, (m : ZMod p) = x) (hirr : P.irrP < B) :
    (baseSearch R T B).isSome := by
  have hF := primeCheck_spec R h
  set C := certOf R T P.xs P.ys P.irrP with hC
  have hCok : primeCheck R T C = true := by
    have := primeCheck_with R T P h (lamOf P.xs.length T.n T.I.δL (T.I.Bc.map (redBL R)) P.xs P.ys)
      (lsOf P.xs.length T.n (T.I.Bc.map (redBL R)) P.xs P.ys) (nsCheck_lamOf _ _ _ _ _ _ hF.ns)
      (detCheck_lsOf _ _ _ _ _ hF.det)
    rw [hP] at this
    exact this
  have hmem : C ∈ candidates R T B := by
    refine List.mem_flatMap.2 ⟨P.xs, ?_, List.mem_flatMap.2 ⟨P.ys, ?_, ?_⟩⟩
    · have hg : P.xs.length = baseGenus T := by have := hF.gen; unfold baseGenus; omega
      rw [xsCands, ← hg]
      refine mem_replicate_sections _ _ fun x hx' ↦ ?_
      obtain ⟨m, hm, rfl⟩ := hx x hx'
      exact List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩
    · refine mem_ys_sections _ _ hF.ysl fun i hi ↦ ?_
      obtain ⟨hl, hnd, -, hk⟩ := hF.base i hi
      refine mem_ysCands hl hnd fun y hy ↦ ?_
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hy
      have := (hk k (by rw [← hl]; exact hk')).1
      rwa [List.getD_eq_getElem _ _ hk'] at this
    · exact List.mem_map.2 ⟨P.irrP, List.mem_range.2 hirr, rfl⟩
  rw [baseSearch, List.find?_isSome]
  exact ⟨C, hmem, hCok⟩

end Search

end Curves
