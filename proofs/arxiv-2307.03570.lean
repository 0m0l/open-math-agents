import OMAStatements.S_arxiv_2307_03570

/-! Use the companion pencil of the minimal polynomial, then represent its left and right
null vectors as mixtures of nearby rational vectors. This makes the absorption probabilities
strictly positive while preserving the zero matrix-game residual at the prescribed value. -/

section

open Finset Filter OMA.S_arxiv_2307_03570
open scoped Topology
namespace OMAAbsorbing

theorem mixed_exists (I : Type) [Fintype I] [Nonempty I] : Nonempty (Mixed I) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨⟨fun j => if i = j then 1 else 0, fun j => by dsimp; split <;> norm_num, by simp⟩⟩

theorem weighted_le {I : Type} [Fintype I] (p : Mixed I) {f : I → ℝ} {c : ℝ}
    (h : ∀ i, f i ≤ c) : (∑ i, p.1 i * f i) ≤ c := by
  calc
    _ ≤ ∑ i, p.1 i * c := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.2.1 i)
    _ = c := by rw [← sum_mul, p.2.2, one_mul]

theorem weighted_ge {I : Type} [Fintype I] (p : Mixed I) {f : I → ℝ} {c : ℝ}
    (h : ∀ i, c ≤ f i) : c ≤ ∑ i, p.1 i * f i := by
  calc
    c = ∑ i, p.1 i * c := by rw [← sum_mul, p.2.2, one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.2.1 i)

theorem guaranteed_bdd {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (a : I → J → ℝ) : BddAbove {v | Guaranteed a v} := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, a i j ≤ c := by
    exact Set.finite_range (fun i => a i j) |>.bddAbove.imp fun c hc i => hc ⟨i,rfl⟩
  exact ⟨c, fun v ⟨p,hp⟩ => (hp j).trans (weighted_le p hc)⟩

theorem guaranteed_nonempty {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (a : I → J → ℝ) : {v | Guaranteed a v}.Nonempty := by
  obtain ⟨p⟩ := mixed_exists I
  obtain ⟨c,hc⟩ := (Set.finite_range (fun p : I × J => a p.1 p.2)).bddBelow
  exact ⟨c,p,fun j => weighted_ge p (fun i => hc ⟨(i,j),rfl⟩)⟩

theorem matrixValue_le_add {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {a b : I → J → ℝ} {ε : ℝ} (h : ∀ i j, a i j ≤ b i j + ε) :
    matrixValue a ≤ matrixValue b + ε := by
  apply csSup_le (guaranteed_nonempty a)
  rintro v ⟨p,hp⟩
  suffices Guaranteed b (v-ε) by
    have hle := le_csSup (guaranteed_bdd b) this
    change v - ε ≤ matrixValue b at hle
    linarith
  refine ⟨p, fun j => ?_⟩
  have he := (hp j).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i j) (p.2.1 i))
  simp only [mul_add, sum_add_distrib, ← sum_mul, p.2.2, one_mul] at he
  linarith

theorem matrixValue_cert {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    {a : I → J → ℝ} {v : ℝ} (p : Mixed I) (q : Mixed J)
    (hp : ∀ j, ∑ i, p.1 i * a i j = v)
    (hq : ∀ i, ∑ j, q.1 j * a i j = v) : matrixValue a = v := by
  have hv : Guaranteed a v := ⟨p, fun j => (hp j).ge⟩
  apply le_antisymm (csSup_le ⟨v,hv⟩ ?_) (le_csSup (guaranteed_bdd a) hv)
  rintro w ⟨p',hp'⟩
  calc
    w ≤ ∑ j, q.1 j * (∑ i, p'.1 i * a i j) := weighted_ge q hp'
    _ = ∑ i, p'.1 i * (∑ j, q.1 j * a i j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = v := by simp only [hq, ← sum_mul, p'.2.2, one_mul]

end OMAAbsorbing

end

section

open Finset Polynomial OMA.S_arxiv_2307_03570
namespace OMAAbsorbing

theorem rational_pencil (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ (d : ℕ) (A : Fin d → Fin d → ℚ) (u v : Fin d → ℝ),
      (∀ i, ∑ j, (A i j : ℝ) * u j = x * u i) ∧
      (∀ j, ∑ i, v i * (A i j : ℝ) = x * v j) ∧
      0 < ∑ i, v i * u i := by
  classical
  have hi := isAlgebraic_iff_isIntegral.mp hx
  let p := minpoly ℚ x
  let q := minpolyDiv ℚ x
  let n := q.natDegree
  have hp : p.natDegree = n+1 := (natDegree_minpolyDiv_succ hi).symm
  have hq : q.coeff n = 1 := (minpolyDiv_monic hi).coeff_natDegree
  let A (i j : Fin (n+1)) : ℚ :=
    (if i.val+1 = j.val then 1 else 0) - if i.val = n then p.coeff j else 0
  let u (i : Fin (n+1)) := x^i.val
  let v (i : Fin (n+1)) := q.coeff i
  have hcast (i j : Fin (n+1)) : (A i j : ℝ) =
      (if i.val+1 = j.val then 1 else 0) - if i.val = n then (p.coeff j : ℝ) else 0 := by
    simp [A, apply_ite (fun y : ℚ => (y : ℝ))]
  have hr (i : Fin (n+1)) : ∑ j, (A i j : ℝ) * u j = x * u i := by
    simp only [hcast, sub_mul, sum_sub_distrib]
    by_cases h : i.val = n
    · have hz : ∀ j : Fin (n+1), n+1 ≠ j.val := fun j => by have := j.isLt; omega
      simp only [h, hz, if_false, if_true, zero_mul, sum_const_zero, zero_sub]
      have hp0 : (p.map (algebraMap ℚ ℝ)).eval x = 0 := by
        rw [eval_map_algebraMap, minpoly.aeval]
      have hpd : (p.map (algebraMap ℚ ℝ)).natDegree = n+1 := by
        rw [(minpoly.monic hi).natDegree_map, hp]
      have hc : (p.coeff (n+1) : ℝ) = 1 := by
        rw [← hp, (minpoly.monic hi).coeff_natDegree]; norm_num
      rw [eval_eq_sum_range, hpd, sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hp0
      simp only [coeff_map] at hp0
      change (∑ j : Fin (n+1), (p.coeff j : ℝ) * x ^ j.val) +
        (p.coeff (n+1) : ℝ) * x ^ (n+1) = 0 at hp0
      rw [hc, one_mul, pow_succ'] at hp0
      simp only [u, h]
      linarith
    · let j : Fin (n+1) := ⟨i.val+1, by have := i.isLt; omega⟩
      simp only [h, if_false, zero_mul, sum_const_zero, sub_zero]
      rw [sum_eq_single j]
      · simp [j, u, pow_succ']
      · intro k _ hk
        have hs : i.val+1 ≠ k.val := fun he => hk (Fin.ext he.symm)
        rw [if_neg hs, zero_mul]
      · simp
  have hcoef (j : ℕ) :
      (p.coeff j : ℝ) = (if j = 0 then 0 else q.coeff (j-1)) - q.coeff j * x := by
    have he := congrArg (fun f : ℝ[X] => f.coeff j) (minpolyDiv_spec ℚ x)
    change (q * (X - C x)).coeff j = (p.map (algebraMap ℚ ℝ)).coeff j at he
    rw [coeff_map, mul_sub, coeff_sub, coeff_mul_C] at he
    cases j with
    | zero => simpa using he.symm
    | succ j => simpa using he.symm
  have hl (j : Fin (n+1)) : ∑ i, v i * (A i j : ℝ) = x * v j := by
    simp only [hcast, mul_sub, sum_sub_distrib]
    have hn : (∑ i : Fin (n+1), v i * (if i.val = n then (p.coeff j : ℝ) else 0))
        = (p.coeff j : ℝ) := by
      rw [sum_eq_single (Fin.last n)]
      · simp [v, hq]
      · intro i _ hnt
        have hne : i.val ≠ n := fun h => hnt (Fin.ext h)
        simp [hne]
      · simp
    rw [hn, hcoef]
    have hshift :
        (∑ i : Fin (n+1), v i * (if i.val+1 = j.val then (1:ℝ) else 0)) =
          (if j.val = 0 then 0 else q.coeff (j.val-1)) := by
      by_cases hz : j.val = 0
      · simp [hz]
      · let k : Fin (n+1) := ⟨j.val-1, by have := j.isLt; omega⟩
        rw [sum_eq_single k]
        · have hkj : k.val+1 = j.val := by dsimp [k]; omega
          simp [hkj, hz, v, k]
        · intro i _ hne
          have he : i.val+1 ≠ j.val := fun h => hne (Fin.ext (by dsimp [k]; omega))
          simp [he]
        · simp
    rw [hshift]
    unfold v
    ring
  have hd : (∑ i, v i * u i) = q.eval x := by
    rw [eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hne : q.eval x ≠ 0 := by
    rw [eval_minpolyDiv_self]
    have hs : p.Separable := (minpoly.irreducible hi).separable
    exact hs.aeval_derivative_ne_zero (minpoly.aeval ℚ x)
  rcases lt_or_gt_of_ne hne with hn | hn
  · refine ⟨n+1,A,u,fun i => -v i,hr,?_,?_⟩
    · intro j
      simp only [neg_mul, sum_neg_distrib, hl, mul_neg]
    · simpa [neg_mul, sum_neg_distrib, hd] using neg_pos.mpr hn
  · exact ⟨n+1,A,u,v,hr,hl,hd.symm ▸ hn⟩

end OMAAbsorbing

end

section

open Finset OMA.S_arxiv_2307_03570
namespace OMAAbsorbing

theorem rat_mix {I : Type} [Fintype I] [DecidableEq I] (u : I → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : (I → Bool) → I → ℚ) (p : Mixed (I → Bool)),
      (∀ b i, dist (X b i : ℝ) (u i) ≤ ε) ∧
      (∀ i, ∑ b, p.1 b * (X b i : ℝ) = u i) := by
  classical
  have hlo (i : I) : ∃ a : ℚ, u i - ε < a ∧ (a:ℝ) < u i :=
    exists_rat_btwn (sub_lt_self _ hε)
  have hhi (i : I) : ∃ a : ℚ, u i < a ∧ (a:ℝ) < u i + ε :=
    exists_rat_btwn (lt_add_of_pos_right _ hε)
  choose L hL hl using hlo
  choose R hr hR using hhi
  let A (i : I) (b : Bool) : ℚ := if b then R i else L i
  let w (i : I) (b : Bool) : ℝ := if b then (u i - L i) / (R i - L i)
    else (R i - u i) / (R i - L i)
  have hpos (i : I) : 0 < (R i : ℝ) - L i := sub_pos.mpr ((hl i).trans (hr i))
  have hw (i : I) (b : Bool) : 0 ≤ w i b := by
    cases b
    · exact div_nonneg (sub_nonneg.mpr (hr i).le) (hpos i).le
    · exact div_nonneg (sub_nonneg.mpr (hl i).le) (hpos i).le
  have hsum (i : I) : ∑ b : Bool, w i b = 1 := by
    rw [Fintype.sum_bool]
    simp only [w, Bool.false_eq_true, if_false, if_true]
    field_simp [ne_of_gt (hpos i)]
    ring
  have hexp (i : I) : (∑ b : Bool, w i b * (A i b : ℝ)) = u i := by
    rw [Fintype.sum_bool]
    simp only [w, A, Bool.false_eq_true, if_false, if_true]
    field_simp [ne_of_gt (hpos i)]
    ring
  let p : Mixed (I → Bool) := ⟨fun b => ∏ i, w i (b i),
    fun b => prod_nonneg fun i _ => hw i (b i), by
      rw [← Fintype.prod_sum]
      simp only [hsum, prod_const_one]⟩
  refine ⟨fun b i => A i (b i),p,?_,?_⟩
  · intro b i
    rw [Real.dist_eq, abs_le]
    cases h : b i <;> simp only [A, h, Bool.false_eq_true, if_false, if_true]
    · constructor <;> linarith [hL i, hl i]
    · constructor <;> linarith [hr i, hR i]
  · intro i
    let f (j : I) (z : Bool) := w j z * if i = j then (A j z : ℝ) else 1
    have hf (b : I → Bool) : (∏ j, f j (b j)) = p.1 b * (A i (b i) : ℝ) := by
      simp only [f, Finset.prod_mul_distrib, p, Finset.prod_ite_eq, mem_univ, if_true]
    simp_rw [← hf]
    rw [← Fintype.prod_sum]
    have hfi : ∑ z, f i z = u i := by simpa [f] using hexp i
    rw [Finset.prod_eq_single i]
    · exact hfi
    · intro j _ hji
      simpa only [f, if_neg (Ne.symm hji), mul_one] using hsum j
    · simp

theorem exists_positive_rational_pencil {d : ℕ} (x : ℝ) (A : Fin d → Fin d → ℚ)
    (u v : Fin d → ℝ)
    (hu : ∀ i, ∑ j, (A i j : ℝ) * u j = x * u i)
    (hv : ∀ j, ∑ i, v i * (A i j : ℝ) = x * v j)
    (hpos : 0 < ∑ i, v i * u i) :
    ∃ (m : ℕ) (_ : 0 < m) (Q C : Fin m → Fin m → ℚ)
      (p q : Mixed (Fin m)),
      (∀ i j, 0 < Q i j) ∧
      (∀ j, ∑ i, p.1 i * ((C i j : ℝ) - x * Q i j) = 0) ∧
      (∀ i, ∑ j, q.1 j * ((C i j : ℝ) - x * Q i j) = 0) := by
  classical
  let dot (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ := ∑ i, p.1 i * p.2 i
  have hcont : Continuous dot := by fun_prop
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont)
    (v,u) (show (v,u) ∈ {p | 0 < dot p} from hpos)
  obtain ⟨L,p,hL,hp⟩ := rat_mix v (half_pos hε)
  obtain ⟨R,q,hR,hq⟩ := rat_mix u (half_pos hε)
  let m := Fintype.card (Fin d → Bool)
  have hm : 0 < m := Fintype.card_pos
  let e : Fin m ≃ (Fin d → Bool) := (Fintype.equivFin _).symm
  let PP (p : Mixed (Fin d → Bool)) : Mixed (Fin m) := ⟨fun i => p.1 (e i),
    fun i => p.2.1 (e i), (e.sum_comp p.1).trans p.2.2⟩
  let Q (i j : Fin m) : ℚ := ∑ k, L (e i) k * R (e j) k
  let C (i j : Fin m) : ℚ := ∑ k, ∑ l, L (e i) k * A k l * R (e j) l
  refine ⟨m,hm,Q,C,PP p,PP q,?_,?_,?_⟩
  · intro i j
    have hd1 := (dist_pi_le_iff (half_pos hε).le).2 (hL (e i))
    have hd2 := (dist_pi_le_iff (half_pos hε).le).2 (hR (e j))
    have hmem : ((fun k => (L (e i) k : ℝ)), (fun k => (R (e j) k : ℝ))) ∈
        Metric.ball (v,u) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact (max_le hd1 hd2).trans_lt (half_lt_self hε)
    have he : 0 < ∑ k, (L (e i) k : ℝ) * R (e j) k := hball hmem
    unfold Q
    exact_mod_cast he
  · intro j
    have hp' (k : Fin d) : ∑ i, (PP p).1 i * (L (e i) k : ℝ) = v k :=
      (e.sum_comp _).trans (hp k)
    simp only [C,Q,Rat.cast_sum,Rat.cast_mul, mul_sub, sum_sub_distrib,
      Finset.mul_sum]
    have hC : (∑ i : Fin m, ∑ k, ∑ l, (PP p).1 i *
        ((L (e i) k : ℝ) * A k l * R (e j) l)) =
        ∑ l, (∑ k, v k * (A k l : ℝ)) * R (e j) l := by
      rw [Finset.sum_comm]
      have hinner (k l : Fin d) :
          (∑ i : Fin m, (PP p).1 i * ((L (e i) k : ℝ) * A k l * R (e j) l)) =
          (v k * (A k l : ℝ)) * R (e j) l := by
        simp_rw [show ∀ i : Fin m, (PP p).1 i *
          ((L (e i) k : ℝ) * A k l * R (e j) l) =
          ((PP p).1 i * L (e i) k) * (A k l * R (e j) l) by intros; ring,
          ← Finset.sum_mul, hp']
        ring
      calc
        _ = ∑ k, ∑ l, (v k * (A k l : ℝ)) * R (e j) l := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun l _ => hinner k l)
        _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    have hQ : (∑ i : Fin m, ∑ k, (PP p).1 i *
        (x * ((L (e i) k : ℝ) * R (e j) k))) =
        ∑ k, (x*v k) * R (e j) k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [show ∀ i : Fin m, (PP p).1 i *
        (x * ((L (e i) k : ℝ) * R (e j) k)) =
        (x * R (e j) k) * ((PP p).1 i * L (e i) k) by intros; ring,
        ← Finset.mul_sum, hp']
      ring
    rw [hC,hQ]
    simp [hv]
  · intro i
    have hq' (k : Fin d) : ∑ j, (PP q).1 j * (R (e j) k : ℝ) = u k :=
      (e.sum_comp _).trans (hq k)
    simp only [C,Q,Rat.cast_sum,Rat.cast_mul, mul_sub, sum_sub_distrib,
      Finset.mul_sum]
    have hC : (∑ j : Fin m, ∑ k, ∑ l, (PP q).1 j *
        ((L (e i) k : ℝ) * A k l * R (e j) l)) =
        ∑ k, (L (e i) k : ℝ) * (∑ l, (A k l : ℝ) * u l) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp_rw [show ∀ (j : Fin m) l, (PP q).1 j *
        ((L (e i) k : ℝ) * A k l * R (e j) l) =
        (L (e i) k * (A k l : ℝ)) * ((PP q).1 j * R (e j) l) by intros; ring,
        ← Finset.mul_sum, hq', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hQ : (∑ j : Fin m, ∑ k, (PP q).1 j *
        (x * ((L (e i) k : ℝ) * R (e j) k))) =
        ∑ k, (L (e i) k : ℝ) * (x*u k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [show ∀ j : Fin m, (PP q).1 j *
        (x * ((L (e i) k : ℝ) * R (e j) k)) =
        (x * L (e i) k) * ((PP q).1 j * R (e j) k) by intros; ring,
        ← Finset.mul_sum, hq']
      ring
    rw [hC,hQ]
    simp [hu]

end OMAAbsorbing

end

section

open Finset Filter OMA.S_arxiv_2307_03570
open scoped Topology NNReal
namespace OMAAbsorbing

theorem finite_positive_lower {I : Type} [Fintype I] [Nonempty I] (a : I → ℝ)
    (h : ∀ i, 0 < a i) : ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ a i := by
  classical
  let F := univ.image a
  have hF : F.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨i,_,hi⟩ := mem_image.mp (min'_mem F hF)
  exact ⟨F.min' hF, hi ▸ h i, fun j => min'_le _ _ (mem_image_of_mem _ (mem_univ j))⟩

theorem discounted_contraction {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (G : Game I J) {ρ δ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hchance : ∀ i j, ρ ≤ (G.chance i j : ℝ)) (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
    ContractingWith ⟨1-ρ,sub_nonneg.mpr hρ'⟩ (operator G δ) := by
  refine ⟨by exact_mod_cast (show 1-ρ < 1 by linarith), LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hA (x y : ℝ) (i : I) (j : J) :
      δ * (G.active i j : ℝ) +
        (1 - δ) * (G.chance i j * G.terminal i j + (1-(G.chance i j : ℝ))*x) ≤
      δ * (G.active i j : ℝ) +
        (1 - δ) * (G.chance i j * G.terminal i j + (1-(G.chance i j : ℝ))*y) +
        (1-ρ) * |x-y| := by
    have hc : 0 ≤ 1-(G.chance i j : ℝ) := sub_nonneg.mpr (by exact_mod_cast (G.chance_mem i j).2)
    have hcoef : 0 ≤ (1-δ) * (1-(G.chance i j : ℝ)) := mul_nonneg (sub_nonneg.mpr hδ.2) hc
    have hn : (1-δ) * (1-(G.chance i j : ℝ)) ≤ 1-ρ := calc
      _ ≤ 1 * (1-(G.chance i j : ℝ)) := mul_le_mul_of_nonneg_right (by linarith [hδ.1]) hc
      _ ≤ _ := by linarith [hchance i j]
    have hle := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) hcoef
    have huv := mul_le_mul_of_nonneg_right hn (abs_nonneg (x-y))
    nlinarith only [hle,huv]
  change dist (operator G δ x) (operator G δ y) ≤ (1-ρ) * dist x y
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  constructor
  · have he := matrixValue_le_add (hA y x)
    rw [abs_sub_comm y x] at he
    change operator G δ y ≤ operator G δ x + (1-ρ) * |x-y| at he
    linarith
  · have he := matrixValue_le_add (hA x y)
    change operator G δ x ≤ operator G δ y + (1-ρ) * |x-y| at he
    linarith

theorem limit_from_certificate {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (G : Game I J) (a : ℝ) (p : Mixed I) (q : Mixed J)
    (hρ : ∀ i j, 0 < G.chance i j) (hg : ∀ i j, G.active i j = 0)
    (hp : ∀ j, ∑ i, p.1 i * ((G.chance i j : ℝ) * ((G.terminal i j : ℝ)-a)) = 0)
    (hq : ∀ i, ∑ j, q.1 j * ((G.chance i j : ℝ) * ((G.terminal i j : ℝ)-a)) = 0) :
    LimitValue G a := by
  classical
  obtain ⟨ρ,hρpos,hρlo⟩ := finite_positive_lower (fun p : I × J => (G.chance p.1 p.2 : ℝ))
    (fun p => by exact_mod_cast hρ p.1 p.2)
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ‹Nonempty J›
  have hρhi : ρ ≤ 1 := (hρlo (i,j)).trans (by exact_mod_cast (G.chance_mem i j).2)
  let hc (δ : ℝ) (hδ : δ ∈ Set.Icc (0:ℝ) 1) :=
    discounted_contraction G hρpos hρhi (fun i j => hρlo (i,j)) hδ
  let v (δ : ℝ) := if hδ : δ ∈ Set.Icc (0:ℝ) 1 then
      (hc δ hδ).fixedPoint else a
  refine ⟨v,?_,?_⟩
  · intro δ hδ
    have hd : δ ∈ Set.Icc 0 1 := ⟨hδ.1.le,hδ.2.le⟩
    rw [show v δ = (hc δ hd).fixedPoint from dif_pos hd]
    exact (hc δ hd).fixedPoint_isFixedPt
  · have hop (δ : ℝ) : operator G δ a = (1-δ)*a := by
      unfold operator
      apply matrixValue_cert p q
      · intro j
        have he (i : I) :
            δ * (G.active i j : ℝ) + (1-δ) *
              (G.chance i j * G.terminal i j + (1-(G.chance i j : ℝ))*a) =
              (1-δ) * ((G.chance i j : ℝ)*((G.terminal i j : ℝ)-a) + a) := by
          rw [hg]; push_cast; ring
        simp only [he]
        simp_rw [← mul_assoc, mul_comm (p.1 _) (1-δ), mul_assoc (1-δ), ← mul_sum]
        simp only [mul_add, sum_add_distrib, hp, ← sum_mul, p.2.2, zero_add, one_mul]
      · intro i
        have he (j : J) :
            δ * (G.active i j : ℝ) + (1-δ) *
              (G.chance i j * G.terminal i j + (1-(G.chance i j : ℝ))*a) =
              (1-δ) * ((G.chance i j : ℝ)*((G.terminal i j : ℝ)-a) + a) := by
          rw [hg]; push_cast; ring
        simp only [he]
        simp_rw [← mul_assoc, mul_comm (q.1 _) (1-δ), mul_assoc (1-δ), ← mul_sum]
        simp only [mul_add, sum_add_distrib, hq, ← sum_mul, q.2.2, zero_add, one_mul]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hdpos : ∀ᶠ δ in (𝓝[>] (0:ℝ)), 0 < δ := self_mem_nhdsWithin
    have hd1 : ∀ᶠ δ in (𝓝[>] (0:ℝ)), δ < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    have hcut : 0 < ε*ρ/(|a|+1) :=
      div_pos (mul_pos hε hρpos) (by positivity)
    have hclose : ∀ᶠ δ in (𝓝[>] (0:ℝ)), δ < ε*ρ/(|a|+1) :=
      (eventually_lt_nhds hcut).filter_mono nhdsWithin_le_nhds
    filter_upwards [hdpos,hd1,hclose] with δ hd hd' hsmall
    have hδ : δ ∈ Set.Icc (0:ℝ) 1 := ⟨hd.le,hd'.le⟩
    rw [show v δ = (hc δ hδ).fixedPoint from dif_pos hδ, dist_comm]
    apply ((hc δ hδ).dist_fixedPoint_le a).trans_lt
    rw [hop, Real.dist_eq, show a-(1-δ)*a = δ*a by ring, abs_mul, abs_of_pos hd]
    change δ*|a| / (1-(1-ρ)) < ε
    rw [show (1:ℝ)-(1-ρ)=ρ by ring, div_lt_iff₀ hρpos]
    have hh := (lt_div_iff₀ (by positivity : 0 < |a|+1)).mp hsmall
    linarith

end OMAAbsorbing

end

section

open Finset OMA.S_arxiv_2307_03570
namespace OMAAbsorbing

theorem realize (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ (m : ℕ) (_ : 0 < m) (G : Game (Fin m) (Fin m)), LimitValue G x := by
  classical
  obtain ⟨d,A,u,v,hu,hv,hpos⟩ := rational_pencil x hx
  obtain ⟨m,hm,Q,C,p,q,hQ,hp,hq⟩ :=
    exists_positive_rational_pencil x A u v hu hv hpos
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨B,hB⟩ := (Set.finite_range (fun ij : Fin m × Fin m => Q ij.1 ij.2)).bddAbove
  obtain ⟨M : ℕ,hM⟩ := exists_nat_gt (max (B:ℝ) 0)
  have hMpos : (0:ℚ) < M := by
    exact_mod_cast (show (0:ℝ) < M from (le_max_right _ _).trans_lt hM)
  have hMQ (i j : Fin m) : Q i j ≤ M := by
    have hBij : Q i j ≤ B := hB ⟨(i,j),rfl⟩
    exact hBij.trans (by exact_mod_cast ((le_max_left (B:ℝ) 0).trans hM.le))
  let G : Game (Fin m) (Fin m) := {
    active := fun _ _ => 0
    chance := fun i j => Q i j / M
    terminal := fun i j => C i j / Q i j
    chance_mem := fun i j =>
      ⟨(div_pos (hQ i j) hMpos).le, (div_le_one hMpos).2 (hMQ i j)⟩
  }
  have he (i j : Fin m) :
      (G.chance i j : ℝ) * ((G.terminal i j : ℝ)-x) =
        ((C i j : ℝ) - x * Q i j) / (M:ℝ) := by
    simp only [G, Rat.cast_div, Rat.cast_natCast]
    have hn : (Q i j : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hQ i j))
    have hn' : (M:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hMpos)
    field_simp
  refine ⟨m,hm,G,limit_from_certificate G x p q
    (fun i j => div_pos (hQ i j) hMpos) (fun _ _ => rfl) ?_ ?_⟩
  · intro j
    simp only [he, ← mul_div_assoc, ← sum_div, hp, zero_div]
  · intro i
    simp only [he, ← mul_div_assoc, ← sum_div, hq, zero_div]

end OMAAbsorbing

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03570.main := by
  intro x hx
  obtain ⟨m,hm,G,hG⟩ := OMAAbsorbing.realize x hx
  exact ⟨m,m,hm,hm,G,hG⟩

end
