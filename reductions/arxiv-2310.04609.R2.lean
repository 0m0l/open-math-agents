import OMAStatements.S_arxiv_2310_04609
import Mathlib

namespace OMA.R_arxiv_2310_04609_R2

open Filter Topology Finset OMA.S_arxiv_2310_04609

/-- Two scalar divergences and the total variation bound on a finite alphabet. -/
def H1 : Prop :=
  ∀ (X : Type) [Fintype X] (p q : X → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
    (∀ i, q i = 0 → p i = 0) → ∑ i, p i = 1 → ∑ i, q i = 1 →
    (∑ i, |p i - q i|) ^ 2 ≤ 4 * ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 ∧
    ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 ≤ ∑ i, p i * Real.log (p i / q i)

/-- The entropy lost in one step is a divergence on ordered pairs. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X] (P : Matrix X X ℝ) (w p q : X → ℝ),
    (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
    (∀ i, 0 < w i) → (∀ j, ∑ i, w i * P i j = w j) →
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ j, ∑ i, p i * P i j = q j) →
    let a := fun e : X × X => p e.1 * P e.1 e.2
    let b := fun e : X × X => w e.1 * P e.1 e.2 * (q e.2 / w e.2)
    (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧
    (∀ e, 0 ≤ a e) ∧ (∀ e, 0 ≤ b e) ∧ (∀ e, b e = 0 → a e = 0) ∧
    ∑ e, a e = 1 ∧ ∑ e, b e = 1 ∧
    ∑ e, a e * Real.log (a e / b e) =
      (∑ i, p i * Real.log (p i / w i)) - ∑ j, q j * Real.log (q j / w j)

/-- A zero field log Sobolev estimate. The second square root can be any
function of the arrival site. No bound at other external fields is needed. -/
def H3 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 3 ≤ d → 0 ≤ β → β < reconstructionThreshold d →
    ∃ (C : ℝ) (m : ℕ) (good : ∀ n : ℕ, Finset (SimpleGraph (Fin n))),
      0 < C ∧ (∀ n, good n ⊆ regularGraphs n d) ∧
      Tendsto (fun n =>
        if (regularGraphs n d).Nonempty then
          ((good n).card : ℝ) / (regularGraphs n d).card else 1) atTop (𝓝 1) ∧
      ∀ n : ℕ, 3 ≤ n → ∀ G ∈ good n, ∀ k ≤ n,
        let P := @transition n k G β
        let w := @gibbs n k G β
        let L := C * (n : ℝ) * Real.log n ^ m
        (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ j, ∑ i, w i * P i j = w j) ∧
        (∀ i, Real.log (1 / w i) ≤ (n : ℝ) ^ 2) ∧
        ∀ p g : State n k → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
          ∑ i, p i * Real.log (p i / w i) ≤ L *
            ∑ e : State n k × State n k, (Real.sqrt (p e.1 * P e.1 e.2) -
              Real.sqrt (w e.1 * P e.1 e.2 * g e.2)) ^ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2310_04609.main := by
  classical
  intro div pair estimate d β hd hb ht
  obtain ⟨C,m,good,hc,sub,lim,ls⟩ := estimate d β hd hb ht
  refine ⟨4*C,m+1,by positivity,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 3,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
      with n hn hn'
    unfold mixedFraction
    dsimp only
    split
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro G hG
      refine mem_filter.mpr ⟨sub _ hG,?_⟩
      intro k hk s
      obtain ⟨pos,row,wp,wn,stat,small,sob⟩ := ls n hn G hG k hk
      let P := @transition n k G β
      let w := @gibbs n k G β
      let L := C * (n : ℝ) * Real.log n ^ m
      have ln : 1 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le (by positivity)).mpr hn'
      have lp : 0 < L := by unfold L; positivity
      have decay (r : ℕ) :
          (∀ i, 0 ≤ (P ^ r) s i) ∧ ∑ i, (P ^ r) s i = 1 ∧
          ∑ i, (P ^ r) s i * Real.log ((P ^ r) s i / w i) ≤
            (n : ℝ) ^ 2 * Real.exp (-(r : ℝ) / L) := by
        induction r with
        | zero =>
          simp [Matrix.one_apply,ite_div]
          constructor
          · intro a b; split <;> norm_num
          · simpa [w] using small s
        | succ r ih =>
          obtain ⟨pos',norm',ha,hb',hs,na,nb,id⟩ :=
            pair _ P w ((P ^ r) s) ((P ^ (r+1)) s) pos row wp stat ih.1 ih.2.1
              (by intro j; rw [pow_succ,Matrix.mul_apply])
          refine ⟨pos',norm',?_⟩
          have loss := (div _ _ _ ha hb' hs na nb).2
          rw [id] at loss
          have gap := (sob _ (fun j => (P ^ (r+1)) s j / w j) ih.1 ih.2.1).trans
            (mul_le_mul_of_nonneg_left loss lp.le)
          let D := ∑ i, (P ^ r) s i * Real.log ((P ^ r) s i / w i)
          have Dp : 0 ≤ D := le_trans (by positivity)
            (div _ _ _ ih.1 (fun i => (wp i).le) (fun i h => ((wp i).ne' h).elim)
              ih.2.1 wn).2
          push_cast
          rw [neg_add,add_div,Real.exp_add,← mul_assoc]
          apply le_trans _ (mul_le_mul_of_nonneg_right ih.2.2 (Real.exp_pos _).le)
          apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) Dp)
          have gap' := (div_le_iff₀' lp).mpr gap
          dsimp only [D,P,w] at *
          rw [mul_add,mul_one,← mul_div_assoc,mul_neg_one,neg_div]
          linarith only [gap']
      let t := ⌈4*C*(n : ℝ)*Real.log n ^ (m+1)⌉₊
      obtain ⟨hp,hm,hD⟩ := decay t
      have bound := div _ _ w hp (fun i => (wp i).le)
        (fun i h => ((wp i).ne' h).elim) hm wn
      have budget : (4 : ℝ) * Real.log n ≤ (t : ℝ) / L := by
        apply (le_div_iff₀ lp).mpr
        apply le_trans _ (Nat.le_ceil _)
        unfold L
        rw [pow_succ]
        exact le_of_eq (by ring)
      have smallD : (n : ℝ)^2 * Real.exp (-(t : ℝ) / L) ≤ Real.exp (-1) ^ 2 := by
        rw [← Real.exp_log (show 0 < (n : ℝ) by positivity),← Real.exp_nat_mul,
          ← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
        rw [neg_div]
        norm_num
        linarith
      have tv := bound.1.trans (mul_le_mul_of_nonneg_left
        (bound.2.trans (hD.trans smallD)) (by norm_num))
      change (∑ i, |(P ^ t) s i - w i|) / 2 ≤ Real.exp (-1)
      nlinarith [Real.exp_pos (-1)]
    · exact le_rfl
  · filter_upwards with n
    unfold mixedFraction
    dsimp only
    split
    · rename_i h
      rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr h : (0 : ℝ) < (regularGraphs n d).card),
        one_mul]
      exact_mod_cast card_filter_le _ _
    · exact le_rfl

end OMA.R_arxiv_2310_04609_R2
