import VerifiedRisch.ConstBase
import VerifiedRisch.ConstRootChain

/-!
# The tower of constants as a base level, with an expression for every code

* `Tower.ex` writes a code of the tower as a constant expression, with the same value (`ex_val`).
* `Tower.level` is the field of the tower as a `ConstLevel`: it can factor polynomials, so towers with roots can start there.
-/

open Polynomial Differential

namespace VerifiedRisch.CTower

open FKt

variable {β : Type}

/-- `Σ pᵢ gⁱ`. -/
def hornerEx {α : Type} (f : α → CExpr) (g : CExpr) : List α → CExpr
  | [] => .num (0, 0)
  | c :: p => .add (f c) (.mul g (hornerEx f g p))

lemma hornerEx_val {α : Type} {f : α → CExpr} {F : α → ℂ} (h : ∀ a, (f a).val = F a) (g : CExpr) :
    ∀ p : List α, (hornerEx f g p).val = polyEval F p g.val
  | [] => by simp [hornerEx, CExpr.val, polyEval, QI.toC_rat]
  | a :: p => by rw [hornerEx, CExpr.val, CExpr.val, h, hornerEx_val h g p, polyEval]

/-- An element of `C(a₁, …, a_r)`, for expressions `p j` of the parameters. -/
def ptEx (b : β → CExpr) (p : ℕ → CExpr) : (r : ℕ) → PT β r → CExpr
  | 0, c => b c
  | r + 1, c => .mul (hornerEx (ptEx b p r) (p r) c.1) (.inv (hornerEx (ptEx b p r) (p r) c.2))

lemma ptEx_val {P : RischOps β} (M0 : Model P) {b : β → CExpr} (hb : ∀ c, (b c).val = M0.val c) {p : ℕ → CExpr} {w : ℕ → ℂ} :
    ∀ (r : ℕ) (_ : ∀ j < r, (p j).val = w j) (c : PT β r), (ptEx b p r c).val = evalCode M0 w r c
  | 0, _, c => hb c
  | r + 1, h, c => by
    have ih := ptEx_val M0 hb r fun j hj ↦ h j (by omega)
    rw [ptEx, CExpr.val, CExpr.val, hornerEx_val ih, hornerEx_val ih, h r (by omega), evalCode, div_eq_mul_inv]

namespace Tower

variable (T : Tower β) (b : β → CExpr)

/-- The parameters below the upper exponentials, as expressions. -/
def par0 (j : ℕ) : CExpr :=
  if j < T.logB.length then .log (.num (T.logB.getD j 0, 0))
  else if T.pi ∧ j = T.logB.length then .log (.num (-1, 0))
  else .exp (b (T.ofCoords (T.expB.getD (j - T.np) [])))

/-- The parameters below the upper logarithms. -/
def par1 (j : ℕ) : CExpr :=
  if j < T.r0 then T.par0 b j else .exp (ptEx b (T.par0 b) T.r0 (T.upL.getD (j - T.r0) (ops T.P T.r0).O.zero))

/-- The parameters. -/
def par (j : ℕ) : CExpr :=
  if j < T.r1 then T.par1 b j else .log (ptEx b (T.par1 b) T.r1 (T.logL.getD (j - T.r1) (ops T.P T.r1).O.zero))

/-- **An expression for a code of the tower**, from expressions for the elements of `C`. -/
def ex (c : PT β T.r) : CExpr := ptEx b (T.par b) T.r c

variable {T b} {ω : ℕ → ℂ} {M0 : Model T.P} (hs : T.Sound ω M0) (hb : ∀ c, (b c).val = M0.val c)
include hs hb

lemma par0_val (j : ℕ) : (T.par0 b j).val = T.wv0 ω j := by
  unfold par0 wv0
  split_ifs with h1 h2
  · rw [CExpr.val, CExpr.val, QI.toC_rat]; push_cast; rfl
  · rw [CExpr.val, CExpr.val, QI.toC_rat]; push_cast; exact Complex.log_neg_one
  · rw [CExpr.val, hb, hs.ofCoords, bval]
    by_cases h : j - T.np < T.expB.length
    · exact hs.expLen _ (List.getD_eq_getElem _ _ h ▸ List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; simp

lemma par1_val (j : ℕ) : (T.par1 b j).val = T.wv1 ω M0 j := by
  unfold par1 wv1
  split_ifs
  · exact par0_val hs hb j
  · rw [CExpr.val, ptEx_val M0 hb T.r0 fun j _ ↦ par0_val hs hb j, uval]

lemma par_val (j : ℕ) : (T.par b j).val = T.wv ω M0 j := by
  unfold par wv
  split_ifs
  · exact par1_val hs hb j
  · rw [CExpr.val, ptEx_val M0 hb T.r1 fun j _ ↦ par1_val hs hb j, lval]

/-- **The expression of a code has the value of the code.** -/
theorem ex_val (hS : RTB.Schanuel.Statement) (c : PT β T.r) : (T.ex b c).val = V hS hs c := by
  rw [ex, ptEx_val M0 hb T.r fun j _ ↦ par_val hs hb j, V, towerModel_val_eq]

end Tower

/-! ### The field of the tower as a level -/

/-- The factors over `C(a₁, …, a_r)`. -/
def ptFac (P : RischOps β) (fac : GPoly β → List (GPoly β)) : (r : ℕ) → GPoly (PT β r) → List (GPoly (PT β r))
  | 0 => fac
  | r + 1 => facKt (ops P r).O (ptFac P fac r)

section

variable {P : RischOps β} (M0 : Model P) (h0 : ∀ a, M0.ev a ∈ Alg) (w : ℕ → ℂ)

lemma ptFac_spec {fac : GPoly β → List (GPoly β)} (hf : FacCl M0.R.M fac) :
    ∀ (r : ℕ) (h : ∀ j < r, Transcendental (Ef w j) (w j)), FacCl (towerModel M0 h0 w r h).1.R.M (ptFac P fac r)
  | 0, _ => hf
  | r + 1, h => facKt_spec (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.R.M (ptFac_spec hf r _) []

lemma towerModel_ok (h1 : ∀ a, M0.R.ldrOk a) :
    ∀ (r : ℕ) (h : ∀ j < r, Transcendental (Ef w j) (w j)) (a : _), (towerModel M0 h0 w r h).1.R.ldrOk a
  | 0, _, a => h1 a
  | _ + 1, _, _ => trivial

end

/-- The field of a tower over a field of constants that can factor. -/
noncomputable def Tower.level {T : Tower β} {ω : ℕ → ℂ} {M0 : Model T.P} (hs : T.Sound ω M0) (hS : RTB.Schanuel.Statement)
    {fac : GPoly β → List (GPoly β)} (hf : FacCl M0.R.M fac) (h1 : ∀ a, M0.R.ldrOk a) : ConstLevel :=
  let M := (towerModel M0 hs.alg (T.wv ω M0) T.r (hs.trans hS)).1
  { α := PT β T.r
    K := M.K
    P := ops T.P T.r
    R := M.R
    const := M.hK
    ok := towerModel_ok M0 hs.alg _ h1 T.r _
    fac := ptFac T.P fac T.r
    fac_spec := ptFac_spec M0 hs.alg _ hf T.r _ }

section

variable {T : Tower β} {ω : ℕ → ℂ} {M0 : Model T.P} (hs : T.Sound ω M0) (hS : RTB.Schanuel.Statement) {fac : GPoly β → List (GPoly β)}
  (hf : FacCl M0.R.M fac) (h1 : ∀ a, M0.R.ldrOk a)

/-- The field of the tower, embedded into `ℂ`. -/
noncomputable def Tower.levelEv : (Tower.level hs hS hf h1).K →+* ℂ := (towerModel M0 hs.alg (T.wv ω M0) T.r (hs.trans hS)).1.ev

/-- The embedding sends a code to the value of its expression. -/
lemma Tower.levelEv_sem {b : β → CExpr} (hb : ∀ c, (b c).val = M0.val c) (c : PT β T.r) :
    Tower.levelEv hs hS hf h1 ((Tower.level hs hS hf h1).R.M.sem c) = (T.ex b c).val := (Tower.ex_val hs hb hS c).symm

/-- The values of the tower lie in every field that has those of `C` and the parameters. -/
lemma Tower.levelEv_mem {F : IntermediateField ℚ ℂ} (h0 : ∀ a, M0.ev a ∈ F) (hF : ∀ j < T.r, T.wv ω M0 j ∈ F) (a : _) :
    Tower.levelEv hs hS hf h1 a ∈ F := by
  have key : ∀ (r : ℕ) (h : ∀ j < r, Transcendental (Ef (T.wv ω M0) j) (T.wv ω M0 j)) (_ : ∀ j < r, T.wv ω M0 j ∈ F) (a : _),
      (towerModel M0 hs.alg (T.wv ω M0) r h).1.ev a ∈ F := by
    intro r
    induction r with
    | zero => exact fun _ _ a ↦ h0 a
    | succ r ih =>
      exact fun h hw a ↦ Model.param_mem _ _ (eval₂_ne_zero _ _ (towerModel M0 hs.alg (T.wv ω M0) r _).2 (h r r.lt_succ_self)) F (ih (fun j hj ↦ h j (by omega)) fun j hj ↦ hw j (by omega)) (hw r r.lt_succ_self) a
  exact key T.r _ hF a

end

/-! ### The field of the roots -/

/-- `gᵏ`. -/
def powEx (g : CExpr) : ℕ → CExpr
  | 0 => .num (1, 0)
  | k + 1 => .mul g (powEx g k)

lemma powEx_val (g : CExpr) : ∀ k, (powEx g k).val = g.val ^ k
  | 0 => by simp [powEx, CExpr.val, QI.toC_rat]
  | k + 1 => by rw [powEx, CExpr.val, powEx_val g k, pow_succ']

/-- `∏ gⱼ^kⱼ` and `Σ q ∏ gⱼ^kⱼ`, as expressions. -/
def monoEx (gs : List CExpr) (e : List ℕ) : CExpr := (List.zipWith powEx gs e).foldr .mul (.num (1, 0))

def radEx (gs : List CExpr) (rad : List (ℚ × List ℕ)) : CExpr :=
  rad.foldr (fun t acc ↦ .add (.mul (.num (t.1, 0)) (monoEx gs t.2)) acc) (.num (0, 0))

lemma monoEx_val : ∀ {gs : List CExpr} {vs : List ℂ}, List.Forall₂ (fun g v ↦ g.val = v) gs vs → ∀ e : List ℕ,
    (monoEx gs e).val = monoV vs e
  | [], [], _, e => by cases e <;> simp [monoEx, monoV, CExpr.val, QI.toC_rat]
  | _ :: _, _ :: _, _, [] => by simp [monoEx, monoV, CExpr.val, QI.toC_rat]
  | g :: gs, v :: vs, .cons hg h, k :: e => by
    have ih := monoEx_val h e
    simp only [monoEx, monoV, List.zipWith_cons_cons, List.foldr_cons] at ih ⊢
    rw [CExpr.val, ih, powEx_val, hg]

lemma radEx_val {gs : List CExpr} {vs : List ℂ} (h : List.Forall₂ (fun g v ↦ g.val = v) gs vs) :
    ∀ rad : List (ℚ × List ℕ), (radEx gs rad).val = radV vs rad
  | [] => by simp [radEx, radV, CExpr.val, QI.toC_rat]
  | t :: rad => by
    have ih := radEx_val h rad
    simp only [radEx, List.foldr_cons] at ih ⊢
    rw [CExpr.val, CExpr.val, ih, monoEx_val h, radV_cons, CExpr.val, QI.toC_rat]

/-- The root `r` over roots with the expressions `gs`: `exp (log b · (1/n))`. -/
def rootEx (gs : List CExpr) (r : RStep) : CExpr :=
  match r.ratQ? with
  | some a => .exp (.mul (.log (.num (a, 0))) (.num (1 / r.n, 0)))
  | none => .exp (.mul (.log (radEx gs r.rad)) (.num (1 / r.n, 0)))

/-- The roots, as expressions, the last first. -/
def genExs : List RStep → List CExpr
  | [] => []
  | r :: rs => rootEx (genExs rs) r :: genExs rs

lemma rootEx_val {rs : List RStep} (h : List.Forall₂ (fun g v ↦ g.val = v) (genExs rs) (rvals rs)) (r : RStep) :
    (rootEx (genExs rs) r).val = rootVal rs r := by
  unfold rootEx
  cases ha : r.ratQ? with
  | some a =>
    rw [rootVal_ofQ ha]
    simp only [CExpr.val, QI.toC_rat]
    push_cast; rw [mul_one_div]
  | none =>
    simp only [CExpr.val, QI.toC_rat, rootVal]
    rw [radEx_val h]
    push_cast; rw [mul_one_div]

lemma genExs_val : ∀ rs : List RStep, List.Forall₂ (fun g v ↦ g.val = v) (genExs rs) (rvals rs)
  | [] => .nil
  | r :: rs => .cons (rootEx_val (genExs_val rs) r) (genExs_val rs)

/-- An element of the field with the roots `rs`, as an expression. -/
def rcEx : (rs : List RStep) → RC rs.length → CExpr
  | [], q => .num (q, 0)
  | r :: rs, c => hornerEx (rcEx rs) (rootEx (genExs rs) r) (show List (RC rs.length) from c)

lemma rcEx_val : ∀ (rs : List RStep) (h : rcOk rs = true) (c : RC rs.length), (rcEx rs c).val = (rcModel rs h).M.val c
  | [], _, q => QI.toC_rat q
  | r :: rs, h, c => by
    have h1 := hornerEx_val (rcEx_val rs (rcOk_cons h).1) (rootEx (genExs rs) r) (show List (RC rs.length) from c)
    rw [rootEx_val (genExs_val rs), ← eval₂_toPoly] at h1
    exact h1.trans (RCModel.step_val r (rcModel_ball rs (rcOk_cons h).1) (rcModel_gens rs (rcOk_cons h).1) h c).symm

/-- The values of the field of the roots lie in every field that has the roots. -/
lemma rcModel_mem {F : IntermediateField ℚ ℂ} : ∀ (rs : List RStep) (h : rcOk rs = true) (_ : ∀ e ∈ genExs rs, e.val ∈ F) (a : _), (rcModel rs h).M.ev a ∈ F
  | [], _, _, a => F.algebraMap_mem (show ℚ from a)
  | r :: rs, h, hF, a => by
    obtain ⟨p, hp⟩ := rcModel_step_ev h a
    rw [hp]
    refine eval₂_mem _ F (rcModel_mem rs (rcOk_cons h).1 fun e he ↦ hF e (List.mem_cons_of_mem _ he)) ?_ p
    exact rootEx_val (genExs_val rs) r ▸ hF _ List.mem_cons_self

lemma rcModel_ok : ∀ (rs : List RStep) (h : rcOk rs = true) (a : _), (rcModel rs h).M.R.ldrOk a
  | [], _, _ => trivial
  | _ :: _, _, _ => trivial

end VerifiedRisch.CTower
