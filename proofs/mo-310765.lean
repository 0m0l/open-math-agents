import OMAStatements.S_mo_310765
import Mathlib
-- Credit: @pankajarm

open Matrix Polynomial

namespace X132w3B

abbrev GLk (k : Type*) [Field k] := Matrix.GeneralLinearGroup (Fin 2) k

section

variable {k : Type*} [Field k]

def SL2 (k : Type*) [Field k] : Subgroup (GLk k) where
  carrier := {g | g.val.det = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.det_mul] at *
    rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    have h : (a.val * (a⁻¹).val).det = 1 := by rw [Units.mul_inv]; simp
    rw [Matrix.det_mul, ha, one_mul] at h
    exact h

def mkU (M : Matrix (Fin 2) (Fin 2) k) (h : M.det = 1) : GLk k :=
  ⟨M, M.adjugate, by rw [Matrix.mul_adjugate, h, one_smul],
    by rw [Matrix.adjugate_mul, h, one_smul]⟩

def mkG (M : Matrix (Fin 2) (Fin 2) k) (h : M.det = 1) : SL2 k := ⟨mkU M h, h⟩

lemma mkG_val (M : Matrix (Fin 2) (Fin 2) k) (h : M.det = 1) :
    ((mkG M h : SL2 k) : GLk k).val = M := rfl

lemma ext' {g h : SL2 k} (e : (g : GLk k).val = (h : GLk k).val) : g = h :=
  Subtype.ext (Units.ext e)

lemma val_mul (g h : SL2 k) :
    ((g * h : SL2 k) : GLk k).val = (g : GLk k).val * (h : GLk k).val := rfl

lemma val_one : ((1 : SL2 k) : GLk k).val = 1 := rfl

lemma det_eq (g : SL2 k) : (g : GLk k).val.det = 1 := g.2

lemma det2 (g : SL2 k) :
    (g : GLk k).val 0 0 * (g : GLk k).val 1 1 - (g : GLk k).val 0 1 * (g : GLk k).val 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact g.2

lemma val_inv (g : SL2 k) : ((g⁻¹ : SL2 k) : GLk k).val = (g : GLk k).val.adjugate := by
  have hd : (g : GLk k).val.det = 1 := g.2
  have h1 : (g : GLk k).val * ((g⁻¹ : SL2 k) : GLk k).val = 1 := by
    rw [← val_mul, mul_inv_cancel]; rfl
  calc _ = (g : GLk k).val.adjugate * ((g : GLk k).val * ((g⁻¹ : SL2 k) : GLk k).val) := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hd, one_smul, Matrix.one_mul]
    _ = _ := by rw [h1, Matrix.mul_one]

lemma eta (g : SL2 k) : (g : GLk k).val = !![(g : GLk k).val 0 0, (g : GLk k).val 0 1;
    (g : GLk k).val 1 0, (g : GLk k).val 1 1] := Matrix.eta_fin_two _

def E12 (t : k) : SL2 k := mkG !![1, t; 0, 1] (by simp [Matrix.det_fin_two])
def E21 (t : k) : SL2 k := mkG !![1, 0; t, 1] (by simp [Matrix.det_fin_two])

lemma E12_zero : E12 (0 : k) = 1 := by
  apply ext'; rw [E12, mkG_val, val_one, Matrix.one_fin_two]
lemma E21_zero : E21 (0 : k) = 1 := by
  apply ext'; rw [E21, mkG_val, val_one, Matrix.one_fin_two]

lemma fac_c (g : SL2 k) (hc : (g : GLk k).val 1 0 ≠ 0) :
    g = E12 (((g : GLk k).val 0 0 - 1) / (g : GLk k).val 1 0) * E21 ((g : GLk k).val 1 0) *
      E12 (((g : GLk k).val 1 1 - 1) / (g : GLk k).val 1 0) := by
  have hd := det2 g
  apply ext'
  rw [val_mul, val_mul, E12, E21, E12, mkG_val, mkG_val, mkG_val, eta g]
  simp only [Matrix.mul_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one]
  set a := (g : GLk k).val 0 0
  set b := (g : GLk k).val 0 1
  set c := (g : GLk k).val 1 0
  set d := (g : GLk k).val 1 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring_nf
  all_goals linear_combination -hd

lemma E21_mul (s t : k) : E21 s * E21 t = E21 (s + t) := by
  apply ext'; rw [val_mul, E21, E21, E21, mkG_val, mkG_val, mkG_val, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma fac (g : SL2 k) : ∃ x c y : k, g = 1 * E12 x * E21 c * E12 y ∨
    g = 1 * E12 x * E21 c * E12 y * E21 1 := by
  by_cases hc : (g : GLk k).val 1 0 = 0
  · set h := g * E21 (-1) with hh
    have hd := det2 g
    have h10 : (h : GLk k).val 1 0 ≠ 0 := by
      rw [hh, val_mul, E21, mkG_val, eta g, Matrix.mul_fin_two]
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      rw [hc] at hd ⊢
      intro h0
      have : (g : GLk k).val 1 1 = 0 := by linear_combination -h0
      rw [this] at hd; simp at hd
    refine ⟨((h : GLk k).val 0 0 - 1) / (h : GLk k).val 1 0, (h : GLk k).val 1 0,
      ((h : GLk k).val 1 1 - 1) / (h : GLk k).val 1 0, Or.inr ?_⟩
    rw [one_mul, ← fac_c h h10, hh, mul_assoc, E21_mul]; norm_num [E21_zero]
  · exact ⟨_, _, _, Or.inl (by rw [one_mul]; exact fac_c g hc)⟩

/-! Zariski connectedness. -/

open OMA.S_mo_310765

lemma aeval_eval {σ : Type} (Q : σ → k[X]) (f : MvPolynomial σ k) (t : k) :
    (MvPolynomial.aeval Q f).eval t = MvPolynomial.eval (fun i => (Q i).eval t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma curve {A : Set (GLk k)} (hA : zariskiClosed A) (γ : k → GLk k)
    (Q : Option (Fin 2 × Fin 2) → k[X]) (hQ : ∀ t i, coordinates (γ t) i = (Q i).eval t)
    (t0 : k) (ht0 : γ t0 ∉ A) : {t | γ t ∈ A}.Finite := by
  obtain ⟨eqs, rfl⟩ := hA
  simp only [Set.mem_ofPred_eq, not_forall] at ht0
  obtain ⟨f, hf, hne⟩ := ht0
  have hx : ∀ t, MvPolynomial.eval (coordinates (γ t)) f = (MvPolynomial.aeval Q f).eval t := by
    intro t; rw [aeval_eval, show coordinates (γ t) = fun i => (Q i).eval t from funext (hQ t)]
  have hP : MvPolynomial.aeval Q f ≠ 0 := by
    intro h0; apply hne; rw [hx, h0, Polynomial.eval_zero]
  apply (Polynomial.finite_setOf_isRoot hP).subset
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  have := ht f hf
  rw [hx] at this
  exact this

lemma propagate {A B : Set (GLk k)} [Infinite k] (hA : zariskiClosed A) (hB : zariskiClosed B)
    (hcov : (SL2 k : Set (GLk k)) ⊆ A ∪ B)
    (hdis : Disjoint ((SL2 k : Set (GLk k)) ∩ A) ((SL2 k : Set (GLk k)) ∩ B))
    (E : k → SL2 k) (Ep : Matrix (Fin 2) (Fin 2) k[X])
    (hE : ∀ t, ((E t : SL2 k) : GLk k).val = Ep.map (fun p => p.eval t)) (hE0 : E 0 = 1)
    (g : SL2 k) (hg : (g : GLk k) ∈ A) (t : k) : ((g * E t : SL2 k) : GLk k) ∈ A := by
  let γ : k → GLk k := fun t => ((g * E t : SL2 k) : GLk k)
  let Q : Option (Fin 2 × Fin 2) → k[X] := fun i => match i with
    | none => 1
    | some (p, q) => ((g : GLk k).val.map Polynomial.C * Ep) p q
  have hQ : ∀ t i, coordinates (γ t) i = (Q i).eval t := by
    intro t i
    rcases i with _ | ⟨p, q⟩
    · simp only [coordinates, Q, γ, Polynomial.eval_one]
      rw [(g * E t).2]; simp
    · simp only [coordinates, Q, γ]
      rw [val_mul, hE]
      simp [Matrix.mul_apply]
  have hγ0 : γ 0 = g := by simp only [γ, hE0, mul_one]
  have hmem : ∀ t, γ t ∈ (SL2 k : Set (GLk k)) := fun t => (g * E t).2
  by_contra hcon
  have hfA := curve hA γ Q hQ t hcon
  have hnB : γ 0 ∉ B := by
    intro hb
    rw [hγ0] at hb
    exact Set.disjoint_left.mp hdis ⟨g.2, hg⟩ ⟨g.2, hb⟩
  have hfB := curve hB γ Q hQ 0 hnB
  apply Set.infinite_univ (α := k)
  apply (hfA.union hfB).subset
  intro t _
  exact hcov (hmem t)

lemma all_in {A B : Set (GLk k)} [Infinite k] (hA : zariskiClosed A) (hB : zariskiClosed B)
    (hcov : (SL2 k : Set (GLk k)) ⊆ A ∪ B)
    (hdis : Disjoint ((SL2 k : Set (GLk k)) ∩ A) ((SL2 k : Set (GLk k)) ∩ B))
    (h1 : (1 : GLk k) ∈ A) : (SL2 k : Set (GLk k)) ⊆ A := by
  have P12 := propagate hA hB hcov hdis E12 !![1, Polynomial.X; 0, 1]
    (fun t => by rw [E12, mkG_val]; ext i j; fin_cases i <;> fin_cases j <;> simp) E12_zero
  have P21 := propagate hA hB hcov hdis E21 !![1, 0; Polynomial.X, 1]
    (fun t => by rw [E21, mkG_val]; ext i j; fin_cases i <;> fin_cases j <;> simp) E21_zero
  intro g hg
  obtain ⟨x, c, y, h | h⟩ := fac (⟨g, hg⟩ : SL2 k)
  · have := P12 _ (P21 _ (P12 1 h1 x) c) y
    rw [← h] at this
    exact this
  · have := P21 _ (P12 _ (P21 _ (P12 1 h1 x) c) y) 1
    rw [← h] at this
    exact this

lemma connected [Infinite k] : zariskiConnected (SL2 k : Set (GLk k)) := by
  intro A B hA hB hcov hdis
  have h1 : (1 : GLk k) ∈ A ∪ B := hcov (SL2 k).one_mem
  rcases h1 with h1 | h1
  · exact Or.inl (all_in hA hB hcov hdis h1)
  · refine Or.inr (all_in hB hA ?_ hdis.symm h1)
    rw [Set.union_comm]; exact hcov

lemma closed : zariskiClosed (SL2 k : Set (GLk k)) := by
  refine ⟨{MvPolynomial.X (some (0, 0)) * MvPolynomial.X (some (1, 1)) -
    MvPolynomial.X (some (0, 1)) * MvPolynomial.X (some (1, 0)) - 1}, ?_⟩
  ext g
  simp only [Set.mem_singleton_iff, forall_eq, map_sub, map_mul, MvPolynomial.eval_X, map_one]
  simp only [coordinates, SetLike.mem_coe]
  change g.val.det = 1 ↔ _
  rw [Matrix.det_fin_two, Set.mem_ofPred_eq, sub_eq_zero]

/-! Normal subgroups in characteristic two. -/

lemma upper [IsAlgClosed k] (H : Subgroup (SL2 k)) (hN : H.Normal) (h : SL2 k) (hh : h ∈ H)
    (hne : h ≠ 1) : ∃ h' ∈ H, h' ≠ 1 ∧ (h' : GLk k).val 1 0 = 0 := by
  by_cases hc : (h : GLk k).val 1 0 = 0
  · exact ⟨h, hh, hne, hc⟩
  set a := (h : GLk k).val 0 0
  set b := (h : GLk k).val 0 1
  set c := (h : GLk k).val 1 0
  set d := (h : GLk k).val 1 1
  have hdet : a * d - b * c = 1 := det2 h
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C 1)
    (by rw [(Polynomial.degree_eq_iff_natDegree_eq_of_pos (n := 2) (by norm_num)).mpr
          (by compute_degree!)]; decide)
  have hroot : l ^ 2 - (a + d) * l + 1 = 0 := by simpa using hl
  let P := mkG !![l - d, -1 / c; c, 0] (by rw [Matrix.det_fin_two_of]; field_simp; ring)
  refine ⟨P⁻¹ * h * P, by simpa using hN.conj_mem h hh P⁻¹, ?_, ?_⟩
  · intro e
    apply hne
    have : h = P * (P⁻¹ * h * P) * P⁻¹ := by group
    rw [this, e]; group
  · rw [val_mul, val_mul, val_inv, mkG_val, Matrix.adjugate_fin_two_of, eta h,
      Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    linear_combination c * hroot + c * hdet

lemma allE12 [IsAlgClosed k] (h2 : (2 : k) = 0) (H : Subgroup (SL2 k)) (hN : H.Normal)
    (h : SL2 k) (hh : h ∈ H) (hne : h ≠ 1) (hc : (h : GLk k).val 1 0 = 0) (s : k) :
    E12 s ∈ H := by
  set a := (h : GLk k).val 0 0
  set b := (h : GLk k).val 0 1
  set d := (h : GLk k).val 1 1
  have hdet : a * d - b * (h : GLk k).val 1 0 = 1 := det2 h
  rw [hc, mul_zero, sub_zero] at hdet
  by_cases ha : a = 1
  · have hd : d = 1 := by rw [ha, one_mul] at hdet; exact hdet
    have hb : b ≠ 0 := by
      intro hb; apply hne; apply ext'
      rw [eta h, val_one, Matrix.one_fin_two]
      change !![a, b; (h : GLk k).val 1 0, d] = _
      rw [ha, hb, hc, hd]
    by_cases hs : s = 0
    · rw [hs, E12_zero]; exact H.one_mem
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (s / b) (n := 2) (by norm_num)
    have hμ0 : μ ≠ 0 := by
      intro h0; rw [h0] at hμ
      have : s / b = 0 := by rw [← hμ]; ring
      rcases div_eq_zero_iff.mp this with h | h <;> contradiction
    let D := mkG !![μ, 0; 0, μ⁻¹] (by rw [Matrix.det_fin_two_of]; field_simp; ring)
    have hm := hN.conj_mem h hh D
    have ha' : (h : GLk k).val 0 0 = 1 := ha
    have hd' : (h : GLk k).val 1 1 = 1 := hd
    have hs' : μ ^ 2 * b = s := by rw [hμ]; field_simp
    convert hm using 1
    apply ext'
    rw [val_mul, val_mul, val_inv, mkG_val, E12, mkG_val, Matrix.adjugate_fin_two_of, eta h,
      Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha', hc, hd'] <;> field_simp
    linear_combination -hs'
  · have ha2 : a ^ 2 - 1 ≠ 0 := by
      intro h0; apply ha
      have : (a - 1) ^ 2 = 0 := by linear_combination h0 - a * h2 + h2
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linear_combination this
    have hm := H.mul_mem hh (hN.conj_mem _ (H.inv_mem hh) (E12 (s / (a ^ 2 - 1))))
    convert hm using 1
    apply ext'
    have ha' : (h : GLk k).val 0 0 = a := rfl
    have hd' : (h : GLk k).val 1 1 = d := rfl
    rw [val_mul, val_mul, val_mul, val_inv, val_inv]
    simp only [E12, mkG_val]
    rw [eta h, Matrix.adjugate_fin_two_of, Matrix.adjugate_fin_two_of]
    simp only [Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha', hc, hd'] <;> field_simp
    all_goals first | linear_combination -hdet | linear_combination s * hdet

lemma normal_part [IsAlgClosed k] (h2 : (2 : k) = 0) (H : Subgroup (SL2 k)) (hN : H.Normal) :
    H = ⊥ ∨ H = ⊤ := by
  rcases H.bot_or_exists_ne_one with hb | ⟨h, hh, hne⟩
  · exact Or.inl hb
  right
  obtain ⟨h', hh', hne', hc'⟩ := upper H hN h hh hne
  have h12 := allE12 h2 H hN h' hh' hne' hc'
  let w := mkG (k := k) !![0, 1; -1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  have h21 : ∀ s, E21 s ∈ H := by
    intro s
    have hm := hN.conj_mem _ (h12 (-s)) w
    convert hm using 1
    apply ext'
    rw [val_mul, val_mul, val_inv, mkG_val, E12, E21, mkG_val, mkG_val,
      Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨x, c, y, e | e⟩ := fac g <;> rw [e]
  · exact H.mul_mem (H.mul_mem (H.mul_mem H.one_mem (h12 x)) (h21 c)) (h12 y)
  · exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem H.one_mem (h12 x)) (h21 c)) (h12 y)) (h21 1)

lemma simple [IsAlgClosed k] [Infinite k] (h2 : (2 : k) = 0) :
    OMA.S_mo_310765.isSimpleAlgebraicGroup (SL2 k) := by
  refine ⟨closed, connected, ⟨E12 1, E21 1, ?_⟩, fun H hN _ _ => normal_part h2 H hN⟩
  intro e
  have := congrArg (fun g : SL2 k => (g : GLk k).val 0 0) e
  simp only [val_mul, E12, E21, mkG_val, Matrix.mul_fin_two] at this
  simp at this

lemma counter.{u, v} : ¬ (∀ (F : Type u) [Field F] [Finite F] (k : Type v) [Field k]
    [Algebra F k] [IsAlgClosure F k] (d : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin d) k))
    (hG : OMA.S_mo_310765.isSimpleAlgebraicGroup G) (σ : G →* G)
    (hσ : OMA.S_mo_310765.isRegularEndomorphism σ)
    (hfixed : Set.Finite {g : G | σ g = g})
    (x : G), IsNilpotent (x.val.val - 1) →
    ∃ n : G, IsConj x n ∧ σ n = n) := by
  intro hmain
  let F := ULift.{u} (ZMod 2)
  let S := ULift.{v} (ZMod 2)
  let k := AlgebraicClosure S
  let φ : F →+* S := (RingHom.id (ZMod 2)).ulift
  let _ : Algebra F k := ((algebraMap S k).comp φ).toAlgebra
  have hφ : Function.Surjective φ := fun y => ⟨⟨y.down⟩, rfl⟩
  have : Algebra.IsAlgebraic F k :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq φ (RingHom.id k) hφ
      (fun _ _ h => h) rfl
  have : IsAlgClosure F k := ⟨inferInstance, inferInstance⟩
  have h2 : (2 : k) = 0 := by
    have : (2 : S) = 0 := by ext; rfl
    rw [← map_ofNat (algebraMap S k) 2, this, map_zero]
  obtain ⟨n, hc, hn⟩ := hmain F k 2 (SL2 k) (simple h2) 1
    (fun i => ⟨MvPolynomial.C (OMA.S_mo_310765.coordinates ((1 : SL2 k) : GLk k) i),
      fun g => by simp⟩)
    ((Set.finite_singleton (1 : SL2 k)).subset (fun g hg => by
      simp only [Set.mem_ofPred_eq, MonoidHom.one_apply] at hg
      exact hg.symm))
    (E12 1) ⟨2, by
      rw [E12, mkG_val, Matrix.one_fin_two, pow_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  rw [MonoidHom.one_apply] at hn
  subst hn
  have := isConj_one_left.mp hc
  have := congrArg (fun g : SL2 k => (g : GLk k).val 0 1) this
  simp [E12, mkG_val, val_one] at this

end

end X132w3B

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310765.main) := X132w3B.counter
