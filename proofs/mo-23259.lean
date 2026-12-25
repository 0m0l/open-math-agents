import OMAStatements.S_mo_23259
import Mathlib
namespace OMA_H_O
open OMA.S_mo_23259

noncomputable def m (a b : ℝ) : ℝ := max 0 (min a b) + min 0 (max a b)

lemma m1 {a b : ℝ} (h : 0 ≤ a) (h2 : a ≤ b) : m a b = a := by
  simp only [m, max_def, min_def]; split_ifs <;> linarith
lemma m2 {a b : ℝ} (h : a ≤ 0) (h2 : b ≤ a) : m a b = a := by
  simp only [m, max_def, min_def]; split_ifs <;> linarith
lemma m3 {a b : ℝ} (h : a ≤ 0) (h2 : 0 ≤ b) : m a b = 0 := by
  simp only [m, max_def, min_def]; split_ifs <;> linarith
lemma mc (a b : ℝ) : m a b = m b a := by unfold m; rw [min_comm a b, max_comm a b]
lemma ms (a : ℝ) : m a a = a := by
  simp only [m, max_def, min_def]; split_ifs <;> linarith
lemma m0 (b : ℝ) : m 0 b = 0 := by
  simp only [m, max_def, min_def]; split_ifs <;> linarith

lemma cases6 (a b : ℝ) (P : Prop) (h1 : 0 ≤ a → a ≤ b → P) (h2 : 0 ≤ b → b ≤ a → P)
    (h3 : a ≤ 0 → b ≤ a → P) (h4 : b ≤ 0 → a ≤ b → P) (h5 : a ≤ 0 → 0 ≤ b → P)
    (h6 : b ≤ 0 → 0 ≤ a → P) : P := by
  rcases le_total 0 a with h | h <;> rcases le_total 0 b with h' | h' <;>
    rcases le_total a b with h'' | h'' <;> tauto

noncomputable def G (u v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (v - u) * m (p.1/u) ((p.2 - p.1)/(1-u)), p.2)

lemma key {u v : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) (A B : ℝ) :
    m ((u*A + (v-u) * m A B)/v) (((1-u)*B - (v-u) * m A B)/(1-v)) = m A B := by
  obtain ⟨u0, u1⟩ := hu
  obtain ⟨v0, v1⟩ := hv
  have w : 0 < 1 - v := by linarith
  have e1 : (u*A + (v-u)*A)/v = A := by field_simp; ring
  have e2 : ((1-u)*B - (v-u)*B)/(1-v) = B := by rw [div_eq_iff w.ne']; ring
  apply cases6 A B <;> intro h h'
  · rw [m1 h h', e1]; exact m1 h (by rw [le_div_iff₀ w]; nlinarith)
  · rw [mc A, m1 h h', e2, mc]; exact m1 h (by rw [le_div_iff₀ v0]; nlinarith)
  · rw [m2 h h', e1]; exact m2 h (by rw [div_le_iff₀ w]; nlinarith)
  · rw [mc A, m2 h h', e2, mc]; exact m2 h (by rw [div_le_iff₀ v0]; nlinarith)
  · rw [m3 h h']; exact m3 (by rw [div_le_iff₀ v0]; nlinarith) (by rw [le_div_iff₀ w]; nlinarith)
  · rw [mc A, m3 h h', mc]
    exact m3 (by rw [div_le_iff₀ w]; nlinarith) (by rw [le_div_iff₀ v0]; nlinarith)

lemma TT {u v : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) (p : ℝ × ℝ) :
    G v u (G u v p) = p := by
  obtain ⟨x, y⟩ := p
  have := key hu hv (x/u) ((y-x)/(1-u))
  rw [mul_div_cancel₀ _ hu.1.ne', mul_div_cancel₀ _ (sub_pos.2 hu.2).ne'] at this
  simp only [G, sub_add_eq_sub_sub, this]
  congr 1; ring

lemma lineG {u v : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) (i : Fin 4) (p : ℝ × ℝ) (h : p ∈ line u i) :
    G u v p ∈ line v i := by
  obtain ⟨x, y⟩ := p
  fin_cases i
  · change x = 0 at h; subst h; simp [G, line, m0]
  · exact h
  · change x = y at h; subst h; simp [G, line, mc _ 0, m0]
  · change x = u * y at h; subst h
    change u*y + (v-u) * m (u*y/u) ((y - u*y)/(1-u)) = v*y
    rw [mul_div_cancel_left₀ _ hu.1.ne', show (y - u*y)/(1-u) = y by
      rw [div_eq_iff (sub_pos.2 hu.2).ne']; ring, ms]; ring

lemma lineH {u v : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) (i : Fin 4)
    (p : ℝ × ℝ) : G u v p ∈ line v i ↔ p ∈ line u i :=
  ⟨fun h => TT hu hv p ▸ lineG hv i _ h, lineG hu i p⟩

lemma mem4 (z x y : ℝ) : (x, y) ∈ fourLines z ↔ x = 0 ∨ y = 0 ∨ x = y ∨ x = z*y := by
  simp [fourLines, Set.mem_iUnion, Fin.exists_fin_succ, line]

lemma lineClosed (z : ℝ) (i : Fin 4) : IsClosed (line z i) := by
  fin_cases i <;> exact isClosed_eq (by fun_prop) (by fun_prop)
lemma lineSmul (z : ℝ) (i : Fin 4) (t : ℝ) (p : ℝ × ℝ) (h : p ∈ line z i) : t • p ∈ line z i := by
  obtain ⟨x, y⟩ := p
  fin_cases i <;> simp_all [line]; ring
lemma fourClosed (z : ℝ) : IsClosed (fourLines z) := isClosed_iUnion_of_finite (lineClosed z)
lemma fourSmul (z : ℝ) (t : ℝ) (p : ℝ × ℝ) (h : p ∈ fourLines z) : t • p ∈ fourLines z :=
  Set.mem_iUnion.2 ((Set.mem_iUnion.1 h).imp fun i => lineSmul z i t p)

lemma blow {S T : Set (ℝ × ℝ)} (hS : ∀ (t : ℝ) p, p ∈ S → t • p ∈ S) (hT : IsClosed T)
    (hT' : ∀ (t : ℝ) p, p ∈ T → t • p ∈ T) {φ : ℝ × ℝ → ℝ × ℝ} (h0 : φ 0 = 0)
    (hd : DifferentiableAt ℝ φ 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ p ∈ S, ‖p‖ < r → φ p ∈ T) (p) (hp : p ∈ S) : fderiv ℝ φ 0 p ∈ T :=
  hT.mem_of_tendsto (hd.hasFDerivAt.lim_real p) <| by
    filter_upwards [((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const p).norm.eventually_lt_const
      (by simpa using hr)] with c hc
    simpa [h0] using hT' c _ (h _ (hS _ p hp) hc)

lemma expand (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x y : ℝ) :
    A (x, y) = (x * (A (1,0)).1 + y * (A (0,1)).1, x * (A (1,0)).2 + y * (A (0,1)).2) := by
  have : ((x, y) : ℝ × ℝ) = x • ((1:ℝ), (0:ℝ)) + y • ((0:ℝ), (1:ℝ)) := by simp
  rw [this, map_add, map_smul, map_smul]; rfl

lemma det {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hA : Function.Injective A) :
    (A (1,0)).1 * (A (0,1)).2 - (A (0,1)).1 * (A (1,0)).2 ≠ 0 := by
  intro h
  have key : ∀ x y : ℝ, A (x, y) = 0 → x = 0 ∧ y = 0 := fun x y e => by
    simpa using hA (e.trans (map_zero A).symm)
  have e1 := key (A (0,1)).2 (-(A (1,0)).2) (by
    rw [expand]; ext <;> simp <;> linarith)
  have e2 := key (A (0,1)).1 (-(A (1,0)).1) (by
    rw [expand]; ext <;> simp <;> linarith)
  exact one_ne_zero (key 1 0 (by ext <;> simp <;> linarith [e1.2, e2.2])).1

lemma alg {a b c d z w : ℝ} (hD : a*d - b*c ≠ 0)
    (h1 : a = 0 ∨ c = 0 ∨ a = c ∨ a = w*c) (h2 : b = 0 ∨ d = 0 ∨ b = d ∨ b = w*d)
    (h3 : a+b = 0 ∨ c+d = 0 ∨ a+b = c+d ∨ a+b = w*(c+d))
    (h4 : z*a+b = 0 ∨ z*c+d = 0 ∨ z*a+b = z*c+d ∨ z*a+b = w*(z*c+d)) 
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    w = z ∨ w = 1 - z ∨ z*w = 1 ∨ w*(1-z) = 1 ∨ z*(1-w) = 1 ∨ z*w = z+w := by
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> subst h1 <;> subst h2 <;>
    first
    | (exfalso; apply hD; ring; done)
    | (rcases h3 with h3 | h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 | h4 <;> grind)

lemma rigid {z w : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hA : Function.Injective A)
    (h : ∀ p ∈ fourLines z, A p ∈ fourLines w) : w = z ∨ w = 1 - z := by
  have h1 := h (1,0) ((mem4 _ _ _).2 (by simp))
  have h2 := h (0,1) ((mem4 _ _ _).2 (by simp))
  have h3 := h (1,1) ((mem4 _ _ _).2 (by simp))
  have h4 := h (z,1) ((mem4 _ _ _).2 (by simp))
  rw [expand, mem4] at h1 h2 h3 h4
  simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2 h3 h4
  obtain ⟨a0, a1⟩ := hz
  obtain ⟨b0, b1⟩ := hw
  rcases alg (det hA) h1 h2 h3 h4 a0.ne' a1.ne b0.ne' b1.ne with e | e | e | e | e | e
  · exact Or.inl e
  · exact Or.inr e
  all_goals exfalso; nlinarith [mul_pos a0 b0, mul_pos a0 (sub_pos.2 b1), mul_pos b0 (sub_pos.2 a1)]

lemma ord {z w : ℝ} {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hA : Function.Injective A)
    (h : ∀ i, ∀ p ∈ line z i, A p ∈ line w i) : z = w := by
  have h1 : (A (1,0)).2 = 0 := h 1 (1,0) rfl
  have h2 : (A (0,1)).1 = 0 := h 0 (0,1) rfl
  have h3 := h 2 (1,1) rfl
  have h4 := h 3 (z,1) (mul_one z).symm
  rw [expand] at h3 h4
  simp only [line, Set.mem_ofPred_eq, one_mul, h1, h2] at h3 h4
  exact mul_right_cancel₀ (b := (A (1,0)).1) (fun e => det hA (by simp [e, h1])) (by linear_combination h4 - w * h3)

noncomputable def F : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
end OMA_H_O

open OMA.S_mo_23259 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_23259.main := by
  have h12 : (1/2:ℝ) ∈ Set.Ioo 0 1 := by norm_num
  refine ⟨⟨fun q => G (1/2) q.1 q.2, fun q => G q.1 (1/2) q.2, ?_, ?_, fun z hz p => TT h12 hz p,
    fun z hz p => TT hz h12 p, fun p => by simp [G], fun z _ => by simp [G, m0],
    fun z hz i p => lineH h12 hz i p, fun z hz p => ?_⟩,
    fun z hz w hw n ⟨φ, h0, hd, hi, r, hr, h⟩ =>
      n (ord hi fun i => blow (lineSmul z i) (lineClosed w i) (lineSmul w i) h0 hd hr (h i)),
    fun z hz w hw => ⟨fun ⟨M, hM⟩ => rigid (A := M) hz hw M.injective fun p hp => (hM p).2 hp, ?_⟩,
    fun z hz w hw n1 n2 ⟨φ, h0, hd, hi, r, hr, h⟩ =>
      (rigid hz hw hi (blow (fourSmul z) (fourClosed w) (fourSmul w) h0 hd hr h)).elim n1 n2, ?_⟩
  iterate 2 (unfold G m; fun_prop (disch := exact fun q h => ne_of_gt (by linarith [h.1.1, h.1.2])))
  · simp only [fourLines, Set.mem_iUnion]
    exact exists_congr fun i => lineH h12 hz i p
  · rintro (e | e) <;> subst e
    · exact ⟨.refl ℝ _, fun _ => .rfl⟩
    · refine ⟨.equivOfInverse F F (fun _ => by simp [F]) (fun _ => by simp [F]),
        fun ⟨x, y⟩ => (mem4 _ (y - x) y).trans (Iff.trans ?_ (mem4 z x y).symm)⟩
      constructor <;> rintro (h | h | h | h) <;> first | (left; linarith) | (right; left; linarith) | (right; right; left; linarith) | (right; right; right; linarith)
  · rintro z hz w hw n1 n2 ⟨φ, ψ, h0, h0', hd, hd', ⟨r, hr, h⟩, r', hr', h2⟩
    refine (rigid hz hw ?_ (blow (fourSmul z) (fourClosed w) (fourSmul w) h0 hd hr' h2)).elim n1 n2
    have hψ : HasFDerivAt ψ (fderiv ℝ ψ (0,0)) (φ (0,0)) := by rw [h0]; exact hd'.hasFDerivAt
    have hu := ((hψ.comp (0,0) hd.hasFDerivAt).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Metric.ball_mem_nhds 0 hr) fun p hp => (h p (mem_ball_zero_iff.1 hp)).symm)).unique
      (hasFDerivAt_id _)
    exact Function.LeftInverse.injective (g := fderiv ℝ ψ (0,0)) fun p => DFunLike.congr_fun hu p
