import OMAStatements.S_oeis_a257639

-- Credit: @nixhound
namespace OMA.R_oeis_a257639_R1

open Finset
open OMA.S_oeis_a257639

-- Count ordered splits of one part, with at most k² invalid choices per partition.
theorem weighted (n k : ℕ) :
    (n-(k*k+k)) * Q n k ≤ ((k+1)*k) * Q n (k+1) := by
  classical
  let cuts (s : Finset ℕ) := s.sigma fun m => Ico 1 m
  let good (s : Finset ℕ) (p : Σ _ : ℕ, ℕ) : Prop :=
    p.2 ≠ p.1-p.2 ∧ p.2 ∉ s ∧ p.1-p.2 ∉ s
  let legal (s : Finset ℕ) := (cuts s).filter (good s)
  let badCode (s : Finset ℕ) (p : Σ _ : ℕ, ℕ) : ℕ × ℕ :=
    if p.2 = p.1-p.2 then (p.1,p.1)
    else if p.2 ∈ s then (p.2,p.1) else (p.1,p.1-p.2)
  let decode (p : ℕ × ℕ) : Σ _ : ℕ, ℕ :=
    if p.1 = p.2 then ⟨p.1,p.1/2⟩
    else if p.1 < p.2 then ⟨p.2,p.1⟩ else ⟨p.1,p.1-p.2⟩

  have bad_bound (s : Finset ℕ) :
      ((cuts s).filter (fun p => ¬ good s p)).card ≤ s.card*s.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (badCode s)
    · intro p hp
      obtain ⟨⟨hm,ha⟩, hn⟩ := (show (p.1 ∈ s ∧ 1 ≤ p.2 ∧ p.2 < p.1) ∧ ¬ good s p by
        simpa [cuts] using hp)
      simp only [good] at hn
      unfold badCode
      split_ifs with h h
      · exact mem_product.mpr ⟨hm,hm⟩
      · exact mem_product.mpr ⟨h,hm⟩
      · exact mem_product.mpr ⟨hm,by tauto⟩
    · have inv (p : Σ _ : ℕ, ℕ) (hp : p ∈ cuts s) : decode (badCode s p) = p := by
        obtain ⟨m,a⟩ := p
        simp only [cuts, mem_sigma, mem_Ico] at hp
        dsimp [badCode, decode]
        split_ifs <;> first | rfl | (congr 1 <;> omega)
      intro x hx y hy he
      rw [← inv x (mem_filter.mp hx).1, ← inv y (mem_filter.mp hy).1, he]

  have cut_bound (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) :
      ∑ i ∈ s, i ≤ (legal s).card + s.card*s.card + s.card := by
    have h := card_filter_add_card_filter_not (s := cuts s) (good s)
    have hc : (cuts s).card + s.card = ∑ i ∈ s, i := by
      simp only [cuts, card_sigma, Nat.card_Ico]
      rw [sum_tsub_distrib s hs]
      simp
      have le : s.card ≤ ∑ i ∈ s, i := calc
        _ = ∑ _ ∈ s, 1 := by simp
        _ ≤ _ := sum_le_sum hs
      omega
    unfold legal
    have := bad_bound s
    omega

  let fibers (n k : ℕ) := (Icc 1 n).powerset.filter fun s => s.card = k ∧ ∑ i ∈ s, i = n
  have mem_fib {s : Finset ℕ} {n k : ℕ} :
      s ∈ fibers n k ↔ s ⊆ Icc 1 n ∧ s.card = k ∧ ∑ i ∈ s, i = n := by simp [fibers]

  let splitSet (s : Finset ℕ) (m a : ℕ) := insert a (insert (m-a) (s.erase m))
  let edgeMap (x : Σ _ : Finset ℕ, Σ _ : ℕ, ℕ) : Σ _ : Finset ℕ, ℕ × ℕ :=
    ⟨splitSet x.1 x.2.1 x.2.2, x.2.2, x.2.1-x.2.2⟩
  let edgeInv (x : Σ _ : Finset ℕ, ℕ × ℕ) : Σ _ : Finset ℕ, Σ _ : ℕ, ℕ :=
    ⟨insert (x.2.1+x.2.2) ((x.1.erase x.2.1).erase x.2.2), x.2.1+x.2.2, x.2.1⟩

  have edges_bound (n k : ℕ) :
      ((fibers n k).sigma legal).card ≤ ((fibers n (k+1)).sigma offDiag).card := by
    apply card_le_card_of_injOn edgeMap
    · rintro ⟨s,m,a⟩ hx
      obtain ⟨hs,hm,ha,ham,hab,has,hbs⟩ :
          s ∈ fibers n k ∧ m ∈ s ∧ 1 ≤ a ∧ a < m ∧ a ≠ m-a ∧ a ∉ s ∧ m-a ∉ s := by
        simpa [cuts, legal, good, and_assoc] using hx
      obtain ⟨hsub,hc,hsum⟩ := mem_fib.mp hs
      have hmn := mem_Icc.mp (hsub hm)
      have hbf : m-a ∉ s.erase m := fun h => hbs (mem_of_mem_erase h)
      have haf : a ∉ insert (m-a) (s.erase m) := by simp [hab,has]
      apply mem_sigma.mpr
      constructor
      · apply mem_fib.mpr
        change insert a (insert (m-a) (s.erase m)) ⊆ _ ∧ _ ∧ _
        refine ⟨insert_subset (mem_Icc.mpr ⟨ha,by omega⟩)
          (insert_subset (mem_Icc.mpr ⟨by omega,by omega⟩) ((erase_subset ..).trans hsub)), ?_, ?_⟩
        · change (insert a (insert (m-a) (s.erase m))).card = _
          rw [card_insert_of_notMem haf, card_insert_of_notMem hbf, card_erase_of_mem hm, hc]
          have := card_pos.mpr ⟨m,hm⟩
          omega
        · change (∑ i ∈ insert a (insert (m-a) (s.erase m)), i) = n
          rw [sum_insert haf,sum_insert hbf]
          have := add_sum_erase s (fun i => i) hm
          omega
      · change (a,m-a) ∈ (insert a (insert (m-a) (s.erase m))).offDiag
        simp [mem_offDiag,hab]
    · have inv (x) (hx : x ∈ (fibers n k).sigma legal) : edgeInv (edgeMap x) = x := by
        obtain ⟨s,m,a⟩ := x
        obtain ⟨_,hm,ha,ham,hab,has,hbs⟩ :
            s ∈ fibers n k ∧ m ∈ s ∧ 1 ≤ a ∧ a < m ∧ a ≠ m-a ∧ a ∉ s ∧ m-a ∉ s := by
          simpa [cuts, legal, good, and_assoc] using hx
        simp [edgeInv,edgeMap,splitSet,hab,has,hbs,show a+(m-a)=m by omega,hm]
      intro x hx y hy he
      rw [← inv x hx, ← inv y hy, he]
  have he := edges_bound n k
  rw [card_sigma,card_sigma] at he
  change _ * (fibers n k).card ≤ _ * (fibers n (k+1)).card
  calc
    _ = ∑ _ ∈ fibers n k, (n-(k*k+k)) := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun s hs => by
      obtain ⟨hsub,hc,hsum⟩ := mem_fib.mp hs
      have h := cut_bound s fun i hi => (mem_Icc.mp (hsub hi)).1
      rw [hc,hsum] at h
      exact show n-(k*k+k) ≤ (legal s).card by omega
    _ ≤ _ := he
    _ = ∑ _ ∈ fibers n (k+1), (k+1)*k := by
      apply sum_congr rfl
      intro s hs
      rw [offDiag_card,(mem_fib.mp hs).2.1,Nat.mul_succ]
      omega
    _ = _ := by simp [Nat.mul_comm]


-- Descent on the far right of the supported row.
def H1 : Prop := ∀ n k : ℕ, 22 ≤ n → 9*n ≤ 8*k^2 → 0 < Q n (k+1) →
  Q n (k+1) < Q n k

-- Uniqueness inside the remaining window.
def H2 : Prop := ∀ n : ℕ, 22 ≤ n → ∃ k : ℕ,
  n ≤ 2*k*(k+1) ∧ 8*(k-1)^2 < 9*n ∧
  ∀ j : ℕ, n ≤ 2*j*(j+1) → 8*(j-1)^2 < 9*n → j ≠ k → Q n j < Q n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257639.main := by
  intro hright hmid n hn
  have pos : 0 < Q n 1 := by
    apply card_pos.mpr
    use {n}
    simp [show 1 ≤ n by omega]
  have zero_out (j : ℕ) (hj : n < j) : Q n j = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hb,hc,_⟩ : s ⊆ Icc 1 n ∧ s.card = j ∧ ∑ i ∈ s, i = n := by
      simpa using hs
    have := card_le_card hb
    simp at this
    omega
  obtain ⟨m,hm,hmax⟩ := exists_max_image (range (n+1)) (Q n) (by simp)
  have max_all : ∀ j, Q n j ≤ Q n m := by
    intro j
    by_cases h : j ≤ n
    · exact hmax j (mem_range.mpr (by omega))
    · rw [zero_out j (by omega)]
      omega
  have window (i : ℕ) (hi : ∀ j, Q n j ≤ Q n i) :
      n ≤ 2*i*(i+1) ∧ 8*(i-1)^2 < 9*n := by
    have hp := pos.trans_le (hi 1)
    constructor
    · by_contra! h
      have hw := weighted n i
      have hcoef : (i+1)*i < n-(i*i+i) := by
        rw [show 2*i*(i+1) = i*i+i+(i+1)*i by ring] at h
        omega
      exact (Nat.mul_lt_mul_of_pos_right hcoef hp).not_ge
        (hw.trans (Nat.mul_le_mul_left _ (hi (i+1))))
    · cases i with
      | zero => simp; omega
      | succ k =>
        simp only [Nat.succ_sub_one]
        by_contra! h
        exact (hright n k hn h hp).not_ge (hi k)
  obtain ⟨k,hk₁,hk₂,hk⟩ := hmid n hn
  obtain ⟨hm₁,hm₂⟩ := window m max_all
  have hmk : m = k := by
    by_contra h
    exact (hk m hm₁ hm₂ h).not_ge (max_all k)
  subst k
  refine ⟨m, fun j hj => lt_of_le_of_ne (max_all j) ?_⟩
  intro he
  obtain ⟨hj₁,hj₂⟩ := window j (fun t => (max_all t).trans_eq he.symm)
  exact (hk j hj₁ hj₂ hj).ne he

end OMA.R_oeis_a257639_R1
