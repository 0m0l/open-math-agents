import OMAStatements.S_mo_491745
import Mathlib

namespace OMA.S_mo_491745

noncomputable section
open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1907.07712.lean#L141-L147 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/opg-partitioning-the-projective-plane.lean#L189-L194 (via LTS Wiki)
theorem representatives (n p : ℕ) [Fact p.Prime] :
    ∃ D : Finset (Fin n → ZMod p), D.card = (p^n-1)/(p-1) ∧
      (∀ d ∈ D, d ≠ 0) ∧
      (∀ u : Fin n → ZMod p, u ≠ 0 → ∃ d ∈ D, ∃ c : ZMod p, c ≠ 0 ∧ d = c • u) ∧
      (∀ d ∈ D, ∀ e ∈ D, ∀ c : ZMod p, d = c • e → d=e) := by
  let P := Projectivization (ZMod p) (Fin n → ZMod p)
  let : Fintype P := Fintype.ofFinite P
  have heq (d e : P) (c : ZMod p) (h : d.rep = c • e.rep) : d = e := by
    rw [← Projectivization.mk_rep d, ← Projectivization.mk_rep e,
      Projectivization.mk_eq_mk_iff' (ZMod p)]
    exact ⟨c, h.symm⟩
  have hinj : Function.Injective (fun d : P => d.rep) := by
    intro d e h
    exact heq d e 1 (by rw [one_smul]; exact h)
  refine ⟨(univ : Finset P).image (fun d => d.rep), ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_eq_nat_card]
    unfold P
    rw [Projectivization.card'']
    simp [Nat.card_eq_fintype_card, ZMod.card]
  · intro d hd
    obtain ⟨u, _, rfl⟩ := mem_image.mp hd
    exact u.rep_nonzero
  · intro u hu
    let x := Projectivization.mk (ZMod p) u hu
    refine ⟨x.rep, mem_image.mpr ⟨x, mem_univ _, rfl⟩, ?_⟩
    have hmk := Projectivization.mk_rep (Projectivization.mk (ZMod p) u hu)
    rw [Projectivization.mk_eq_mk_iff] at hmk
    obtain ⟨a, ha⟩ := hmk
    exact ⟨a.val, a.ne_zero, ha.symm⟩
  · intro d hd e he c hc
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd
    obtain ⟨y, _, rfl⟩ := mem_image.mp he
    exact congrArg Projectivization.rep (heq x y c hc)

theorem basis {n p : ℕ} [Fact p.Prime] (d : Fin n → ZMod p) (hd : d ≠ 0) :
    ∃ (i : Fin n) (v : Fin n → ℤ), v i = 1 ∧ Function.Injective (transform p i v) ∧
      Set.range (transform p i v) = query d := by
  have hp : p.Prime := Fact.out
  have hp' : Fact (1 < p) := ⟨hp.one_lt⟩
  have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  let v (j : Fin n) : ℤ := ((d i)⁻¹ * d j).val
  have hv : v i = 1 := by
    simp only [v, inv_mul_cancel₀ hi, ZMod.val_one, Nat.cast_one]
  have hvj (j : Fin n) : (v j : ZMod p) = (d i)⁻¹ * d j := by
    simp only [v, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨i, v, hv, ?_, ?_⟩
  · intro x y h
    have hxy : x i = y i := by simpa [transform, hv] using congrFun h i
    funext j
    by_cases hj : j = i
    · exact hj ▸ hxy
    apply mul_left_cancel₀ hpn
    simpa only [transform, if_neg hj, hxy, add_right_inj] using congrFun h j
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(z i : ZMod p) * (d i)⁻¹, ?_⟩
      funext j
      simp only [residue, transform, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_ite, Int.cast_zero, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, ite_self, add_zero, hvj, mul_assoc]
    · rintro ⟨c, hc⟩
      have hcast (j : Fin n) : (x j : ZMod p) = c * d j := congrFun hc j
      have hdiv (j : Fin n) : (p:ℤ) ∣ x j - x i * v j := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_mul, hvj, hcast, hcast,
          ← mul_assoc, mul_assoc c (d i), mul_inv_cancel₀ hi, mul_one]
      choose z hz using hdiv
      refine ⟨Function.update z i (x i), ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simp [transform, hv]
      · simp only [transform, Function.update_self, Function.update_of_ne hj, if_neg hj,
          ← hz, add_sub_cancel]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-287363.lean#L63-L70 (via LTS Wiki)
private lemma norm_add_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t : ℝ) :
    ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * inner ℝ x y + t ^ 2 * ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_smul_left, real_inner_comm y x]
  simp only [conj_trivial]
  ring

-- Shortened by casting to integers before completing the square.
-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_meta_69759.lean#L124-L144 (via LTS Wiki)
private lemma nat_four_mul_le_sq_add (x y : Nat) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  suffices h : 4 * ((x : ℤ) * y) ≤ (x + (y : ℤ)) * (x + (y : ℤ)) by exact_mod_cast h
  nlinarith only [sq_nonneg ((x : ℤ) - y)]

theorem isolation {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v x : E} {γ : ℝ} {p t : ℕ} (hp : 0 < p) (ht : t < p) (hv : 0 < ‖v‖)
    (hg : γ^2 + ((p^2/4:ℕ):ℝ) < (p:ℝ)^2)
    (hw : ‖(t:ℝ) • v + (p:ℝ) • x‖ ≤ γ * ‖v‖)
    (hx : ‖v‖ ≤ ‖x‖) (hy : ‖v‖ ≤ ‖x+v‖) : False := by
  have hb : t * (p - t) ≤ p^2 / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [Nat.mul_comm _ 4, sq]
    simpa only [Nat.add_sub_of_le ht.le] using nat_four_mul_le_sq_add t (p-t)
  have hbr : (t:ℝ) * ((p:ℝ) - t) ≤ ((p^2/4:ℕ):ℝ) := by
    rw [← Nat.cast_sub ht.le]
    exact_mod_cast hb
  have he : ‖(t:ℝ) • v + (p:ℝ) • x‖^2 + t*((p:ℝ)-t)*‖v‖^2 =
      p*((p:ℝ)-t)*‖x‖^2 + p*(t:ℝ)*‖x+v‖^2 := by
    rw [norm_add_smul_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, norm_add_sq_real, real_inner_comm v x]
    ring
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have ht' : (t:ℝ) < p := by exact_mod_cast ht
  have hgap := mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (add_le_add_right hbr (γ^2)) hg) (sq_pos_of_pos hv)
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hx 2)
    (mul_nonneg hp'.le (sub_nonneg.mpr ht'.le))
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hy 2)
    (mul_nonneg hp'.le (Nat.cast_nonneg (α := ℝ) t))
  linarith only [he, hgap, h₁, h₂, pow_le_pow_left₀ (norm_nonneg _) hw 2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos245.erdos_245.lean#L3297-L3324 (via LTS Wiki)
theorem shortest_in {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : (Fin n → ℝ) →ₗ[ℝ] E) (hb : Function.Injective b) (S : Set (Fin n → ℤ))
    (hs : ∃ x ∈ S, x ≠ 0) :
    ∃ v ∈ S, v ≠ 0 ∧ ∀ x ∈ S, x ≠ 0 → ‖vec b v‖ ≤ ‖vec b x‖ := by
  obtain ⟨u, hu, hu0⟩ := hs
  obtain ⟨K, -, hK⟩ := b.injective_iff_antilipschitz.mp hb
  let T := {x : Fin n → ℤ | x ∈ S ∧ x ≠ 0 ∧ ‖vec b x‖ ≤ ‖vec b u‖}
  have hfin : T.Finite := by
    refine (isCompact_closedBall (0 : Fin n → ℤ) ((K:ℝ) * ‖vec b u‖)).finite_of_discrete.subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := hK.le_mul_dist (fun i => (x i : ℝ)) 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hx.2.2 K.coe_nonneg))
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Int.norm_cast_real] using norm_le_pi_norm (fun j => (x j : ℝ)) i
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image T (fun x => ‖vec b x‖) hfin ⟨u, hu, hu0, le_rfl⟩
  refine ⟨v, hv.1, hv.2.1, ?_⟩
  intro x hx hx0
  rcases le_total ‖vec b x‖ ‖vec b u‖ with h|h
  · exact hmin x ⟨hx, hx0, h⟩
  · exact hv.2.2.trans h

theorem shortest {n : ℕ} (hn : 0 < n) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : (Fin n → ℝ) →ₗ[ℝ] E) (hb : Function.Injective b) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ ∀ x : Fin n → ℤ, x ≠ 0 → ‖vec b v‖ ≤ ‖vec b x‖ := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨v, -, hv, hmin⟩ := shortest_in b hb Set.univ ⟨1, Set.mem_univ _, one_ne_zero⟩
  exact ⟨v, hv, fun x => hmin x (Set.mem_univ _)⟩

section

variable {n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {b : (Fin n → ℝ) →ₗ[ℝ] E} {v w : Fin n → ℤ} {γ : ℝ}
variable {D : Finset (Fin n → ZMod p)} {R : (Fin n → ZMod p) → Fin n → ℤ}

lemma vec_add (v w : Fin n → ℤ) : vec b (v+w) = vec b v + vec b w := by
  unfold vec
  rw [← map_add]
  congr 1
  funext i
  simp

lemma vec_neg (v : Fin n → ℤ) : vec b (-v) = -vec b v := by
  unfold vec
  rw [← map_neg]
  congr 1
  funext i
  simp

lemma vec_nsmul (k : ℕ) (v : Fin n → ℤ) : vec b (k • v) = (k:ℝ) • vec b v := by
  unfold vec
  rw [← map_smul]
  congr 1
  funext i
  simp

lemma vec_pos (hb : Function.Injective b) (hv : v ≠ 0) : 0 < ‖vec b v‖ := by
  refine norm_pos_iff.mpr (fun h => hv ?_)
  have he : (fun i => (v i : ℝ)) = 0 := hb (h.trans (map_zero b).symm)
  funext i
  simpa using congrFun he i

-- Adapt the primitivity argument to every vector shorter than p times the minimum.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos245.erdos_245.lean#L3209-L3249 (via LTS Wiki)
lemma residue_ne (hmin : ∀ x : Fin n → ℤ, x ≠ 0 → ‖vec b v‖ ≤ ‖vec b x‖)
    (hw : w ≠ 0) (hs : ‖vec b w‖ < (p:ℝ) * ‖vec b v‖) : residue p w ≠ 0 := by
  intro h
  have hd (i : Fin n) : (p:ℤ) ∣ w i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
  choose x hx using hd
  have he : w = p • x := by
    funext i
    simp only [hx, Pi.smul_apply, nsmul_eq_mul]
  have hx0 : x ≠ 0 := by
    intro h0
    exact hw (by rw [he, h0, smul_zero])
  rw [he, vec_nsmul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs
  exact hs.not_ge (mul_le_mul_of_nonneg_left (hmin x hx0) (Nat.cast_nonneg _))

lemma candidate_mem {d : Fin n → ZMod p} (hd : d ∈ D) {k : ℕ} (hk : 0 < k)
    (hkp : k < p) (hv : v ≠ 0) (he : R d = k • v) : v ∈ candidates D R := by
  refine mem_erase.mpr ⟨hv, mem_image.mpr ⟨(d,k), mem_product.mpr
    ⟨hd, mem_Ico.mpr ⟨hk, hkp⟩⟩, ?_⟩⟩
  funext i
  change R d i / (k:ℤ) = v i
  rw [he, Pi.smul_apply, nsmul_eq_mul, Int.mul_ediv_cancel_left _ (by positivity)]

lemma answers_exist (hn : 0 < n) (hp : 0 < p) (hγ : 1 ≤ γ) (hb : Function.Injective b)
    (D : Finset (Fin n → ZMod p)) : ∃ R, Answers b γ D R := by
  have hs (d : Fin n → ZMod p) : ∃ x ∈ query d, x ≠ 0 := by
    refine ⟨fun _ => p, ⟨0, ?_⟩, ?_⟩
    · funext i
      simp [residue]
    · intro h
      exact hp.ne' (by simpa using congrFun h ⟨0, hn⟩)
  choose R hm hz hmin using fun d => shortest_in b hb (query d) (hs d)
  exact ⟨R, fun d _ => ⟨hm d, hz d, fun x hx hx0 =>
    (hmin d x hx hx0).trans (le_mul_of_one_le_left (norm_nonneg _) hγ)⟩⟩

/-- Recover a shortest vector or its negative from one of the answers.
The other answers need not have any special form. -/
theorem recover [Fact p.Prime] (hn : 0 < n) (hγ : 1 ≤ γ)
    (hg : γ^2 + ((p^2/4:ℕ):ℝ) < (p:ℝ)^2) (hb : Function.Injective b)
    (hcov : ∀ u : Fin n → ZMod p, u ≠ 0 → ∃ d ∈ D, ∃ c : ZMod p, c ≠ 0 ∧ d = c • u)
    (hR : Answers b γ D R) :
    ∃ u ∈ candidates D R, ∀ x : Fin n → ℤ, x ≠ 0 → ‖vec b u‖ ≤ ‖vec b x‖ := by
  have hp : p.Prime := Fact.out
  have hgp : γ < (p:ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (p^2/4)]
  obtain ⟨v, hv, hmin⟩ := shortest hn b hb
  have hvp := vec_pos hb hv
  have hgap := mul_lt_mul_of_pos_right hgp hvp
  have hvr := residue_ne hmin hv ((le_mul_of_one_le_left hvp.le hγ).trans_lt hgap)
  obtain ⟨d, hd, c, hc, hdc⟩ := hcov _ hvr
  have hvd : v ∈ query d := ⟨c⁻¹, by rw [hdc, inv_smul_smul₀ hc]⟩
  obtain ⟨⟨a, ha⟩, hw, happ⟩ := hR d hd
  have hbound := happ v hvd hv
  have hwr := residue_ne hmin hw (hbound.trans_lt hgap)
  conv at ha => rhs; rw [hdc, ← mul_smul]
  let t := (a*c).val
  have ht : t < p := (a*c).val_lt
  have htp : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hz : a*c = 0 := by
      rw [← ZMod.natCast_zmod_val (a*c), show (a*c).val = 0 from h0, Nat.cast_zero]
    exact hwr (by rw [ha, hz, zero_smul])
  have hdv (i : Fin n) : (p:ℤ) ∣ R d i - (t:ℤ) * v i := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_mul, Int.cast_natCast,
      show (t : ZMod p) = a*c from ZMod.natCast_zmod_val _]
    exact (congrFun ha i).symm
  choose x hx using hdv
  have he : R d = t • v + p • x := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ← hx, add_sub_cancel]
  have halt : x = 0 ∨ x + v = 0 := by
    by_contra! hx0
    rw [he, vec_add, vec_nsmul, vec_nsmul] at hbound
    exact isolation hp.pos ht hvp hg hbound (hmin x hx0.1)
      (by rw [← vec_add]; exact hmin _ hx0.2)
  rcases halt with h0 | h0
  · rw [h0, smul_zero, add_zero] at he
    exact ⟨v, candidate_mem hd htp ht hv he, hmin⟩
  · have he' : R d = (p-t) • (-v) := by
      have hs : p • (-v) = (p-t) • (-v) + t • (-v) := by
        rw [← add_smul, Nat.sub_add_cancel ht.le]
      rw [he, eq_neg_of_add_eq_zero_left h0, hs, smul_neg t]
      abel
    refine ⟨-v, candidate_mem hd (by omega) (by omega) (neg_ne_zero.mpr hv) he', ?_⟩
    rw [vec_neg, norm_neg]
    exact hmin

end

end
end OMA.S_mo_491745

open OMA.S_mo_491745 Finset

theorem OMA.solution : type_of% @OMA.S_mo_491745.main := by
  intro n p hn hp γ hγ hg
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, hcard, hnz, hcov, huniq⟩ := representatives n p
  refine ⟨D, hcard, ?_, fun d hd => ⟨hnz _ hd, basis d (hnz _ hd)⟩, ?_⟩
  · intro d hd e he heq
    let z : Fin n → ℤ := fun i => (d i).val
    have hz : residue p z = d := by
      funext i
      simp [z, residue]
    have hzd : z ∈ query d := ⟨1, by rw [one_smul, hz]⟩
    rw [heq] at hzd
    obtain ⟨c, hc⟩ := hzd
    exact huniq _ hd _ he c (hz.symm.trans hc)
  intro E _ _ b hb
  refine ⟨answers_exist hn hp.pos hγ hb D, ?_⟩
  intro R hR
  obtain ⟨u, hu, hbest⟩ := recover hn hγ hg hb hcov hR
  refine ⟨⟨u, hu⟩, ?_, ?_⟩
  · unfold candidates
    refine card_erase_le.trans (card_image_le.trans ?_)
    rw [card_product, Nat.card_Ico]
  · intro w hw hmin
    exact ⟨(mem_erase.mp hw).1, fun x hx => (hmin u hu).trans (hbest x hx)⟩
