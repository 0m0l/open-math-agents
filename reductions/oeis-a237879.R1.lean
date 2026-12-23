import OMAStatements.S_oeis_a237879

-- Credit: @nixhound
namespace OMA.R_oeis_a237879_R1

open OMA.S_oeis_a237879 Finset

/-- The count on the full integer interval must reach the next square. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ IsSquare (tw n) →
  (Nat.sqrt (tw n) + 1)^2 ≤ tw (n*n)

/-- When all square plateaus in the window are short, a square-rank twin endpoint
has enough room before the next twin endpoint to absorb its modular offset. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ IsSquare (tw n) →
  (∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ n < p+2 ∧ p+2 ≤ n*n ∧ IsSquare (tw (p+2))) →
  (∀ lo : ℕ, n ≤ lo → lo+n-1 ≤ n*n → IsSquare (tw lo) → tw lo ≠ tw (lo+n-1)) →
  ∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ n < p+2 ∧ p+2 ≤ n*n ∧ IsSquare (tw (p+2)) ∧
    ∀ q : ℕ, q.Prime → (q+2).Prime → p < q → n-1-((p+1)%n) < q-p

theorem tw_mono : Monotone tw := by
  intro lo hi h
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_range] at hp ⊢
  exact ⟨by omega, hp.2.1, hp.2.2.1, by omega⟩

theorem tw_succ_le (n : ℕ) : tw (n+1) ≤ tw n + 1 := by
  let F (i : ℕ) := (range (i+1)).filter (fun p => p.Prime ∧ (p+2).Prime ∧ p+2 ≤ i)
  change (F (n+1)).card ≤ (F n).card + 1
  have sub : F (n+1) ⊆ insert (n-1) (F n) := by
    intro p hp
    simp only [F, mem_filter, mem_range] at hp
    rw [mem_insert]
    by_cases h : p+2 ≤ n
    · right; exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp.2.1,hp.2.2.1,h⟩
    · left; omega
  exact (card_le_card sub).trans (card_insert_le ..)

theorem tw_flat_iff {lo hi : ℕ} (hlh : lo ≤ hi) : tw lo = tw hi ↔
    ∀ p : ℕ, p.Prime → (p+2).Prime → p+2 ≤ hi → p+2 ≤ lo := by
  let S (x : ℕ) := (Finset.range (x+1)).filter (fun p ↦ p.Prime ∧ (p+2).Prime ∧ p+2 ≤ x)
  have mem (x p : ℕ) : p ∈ S x ↔ p.Prime ∧ (p+2).Prime ∧ p+2 ≤ x := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right,fun h ↦ ⟨by omega,h⟩⟩
  have sub : S lo ⊆ S hi := by
    intro p hp
    obtain ⟨a,b,c⟩ := (mem lo p).mp hp
    exact (mem hi p).mpr ⟨a,b,c.trans hlh⟩
  change (S lo).card = (S hi).card ↔ _
  constructor
  · intro h p hp hp' hhi
    have eq := Finset.eq_of_subset_of_card_le sub h.ge
    have hx : p ∈ S hi := (mem hi p).mpr ⟨hp,hp',hhi⟩
    rw [← eq] at hx
    exact ((mem lo p).mp hx).2.2
  · intro h
    apply congrArg Finset.card (Finset.Subset.antisymm sub ?_)
    intro p hp
    obtain ⟨a,b,c⟩ := (mem hi p).mp hp
    exact (mem lo p).mpr ⟨a,b,h p a b c⟩

theorem start_of_plateau (x : ℕ) :
    ∃ lo ≤ x, (lo = 0 ∨ ∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ p+2 = lo) ∧ tw lo = tw x := by
  induction x with
  | zero => exact ⟨0,le_rfl,Or.inl rfl,rfl⟩
  | succ x ih =>
    by_cases h : ∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ p+2 = x+1
    · exact ⟨x+1,le_rfl,Or.inr h,rfl⟩
    obtain ⟨lo,hl,he,hflat⟩ := ih
    refine ⟨lo,by omega,he,hflat.trans ((tw_flat_iff (Nat.le_succ x)).mpr ?_)⟩
    intro p hp hp' hpx
    by_contra!
    exact h ⟨p,hp,hp',by omega⟩

theorem bounded_attainment {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hu : ∀ i, f (i+1) ≤ f i+1) {y M : ℕ} (hy : y ≤ f M) :
    ∃ x ≤ M, f x = y := by
  induction M with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ M ih =>
    by_cases h : y ≤ f M
    · obtain ⟨x,hx,hxy⟩ := ih h
      exact ⟨x,by omega,hxy⟩
    · exact ⟨M+1,le_rfl,by have := hu M; omega⟩

theorem next_square_at_twin {n M : ℕ} (hg : (Nat.sqrt (tw n)+1)^2 ≤ tw M) :
    ∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ n < p+2 ∧ p+2 ≤ M ∧
      tw (p+2) = (Nat.sqrt (tw n)+1)^2 := by
  obtain ⟨x,hx,he⟩ := bounded_attainment (f := tw) (by decide) tw_succ_le hg
  obtain ⟨lo,hl,hlo,hflat⟩ := start_of_plateau x
  have heq := hflat.trans he
  have hlt : tw n < tw lo := by rw [heq]; exact Nat.lt_succ_sqrt' _
  have hnlo : n < lo := lt_of_not_ge (fun h ↦ hlt.not_ge (tw_mono h))
  rcases hlo with rfl | ⟨p,hp,hp',rfl⟩
  · omega
  · exact ⟨p,hp,hp',hnlo,hl.trans hx,heq⟩


theorem multiple_in_interval_iff {n lo hi : ℕ} (hn : 0 < n) :
    (∃ k : ℕ, 0 < k ∧ k ≤ n ∧ lo ≤ k*n ∧ k*n ≤ hi) ↔
      lo ≤ n*n ∧ n * max 1 (lo ⌈/⌉ n) ≤ hi := by
  constructor
  · rintro ⟨k,hk,hkn,hlo,hhi⟩
    constructor
    · exact hlo.trans (Nat.mul_le_mul_right n hkn)
    · apply le_trans _ (show n*k ≤ hi by simpa [Nat.mul_comm] using hhi)
      apply Nat.mul_le_mul_left n
      exact max_le hk ((ceilDiv_le_iff_le_mul hn).mpr (by simpa [Nat.mul_comm] using hlo))
  · rintro ⟨hlo,hhi⟩
    refine ⟨max 1 (lo ⌈/⌉ n), ?_, ?_, ?_, ?_⟩
    · exact le_max_left 1 (lo ⌈/⌉ n)
    · exact max_le hn ((ceilDiv_le_iff_le_mul hn).mpr hlo)
    · rw [Nat.mul_comm]
      exact (ceilDiv_le_iff_le_mul hn).mp (le_max_right _ _)
    · simpa [Nat.mul_comm] using hhi


theorem plateau_yields_square {n lo hi : ℕ} (hn : 0 < n)
    (hs : IsSquare (tw lo)) (hflat : tw lo = tw hi)
    (hlo : lo ≤ n*n) (hhi : n * max 1 (lo ⌈/⌉ n) ≤ hi) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ IsSquare (tw (k*n)) := by
  obtain ⟨k,hk,hkn,hl,hr⟩ := (multiple_in_interval_iff hn).mpr ⟨hlo,hhi⟩
  have hgap := (tw_flat_iff (hl.trans hr)).mp hflat
  have heq := (tw_flat_iff hl).mpr fun p hp hp' h ↦ hgap p hp hp' (h.trans hr)
  exact ⟨k,hk,hkn,heq ▸ hs⟩


theorem first_multiple_lt_add {lo n : ℕ} (hlo : 0 < lo) (hn : 0 < n) :
    n * max 1 (lo ⌈/⌉ n) < lo+n := by
  let k := lo ⌈/⌉ n
  have hk : 0 < k := by
    by_contra!
    have h := (ceilDiv_le_iff_le_mul hn).mp (show lo ⌈/⌉ n ≤ 0 from this)
    simp_all
  have hprev : ¬ lo ≤ n*(k-1) := by
    intro h
    have := (ceilDiv_le_iff_le_mul hn).mpr h
    change k ≤ k-1 at this
    omega
  change n * max 1 k < _
  rw [max_eq_right hk]
  have hsucc : k = (k-1)+1 := by omega
  calc
    n*k = n*(k-1)+n := by conv_lhs => rw [hsucc, Nat.mul_add]; simp
    _ < lo+n := by omega


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237879.main := by
  intro hg hs n hn
  by_cases hsq : IsSquare (tw n)
  · exact ⟨1,by omega,hn,by simpa using hsq⟩
  obtain ⟨s,hp,ht,hl,hr,he⟩ := next_square_at_twin (hg n hn hsq)
  have here : IsSquare (tw (s+2)) := ⟨_, by simpa [pow_two] using he⟩
  by_cases short : ∀ lo : ℕ, n ≤ lo → lo+n-1 ≤ n*n → IsSquare (tw lo) → tw lo ≠ tw (lo+n-1)
  · obtain ⟨p,_,_,_,hb,hps,gap⟩ := hs n hn hsq ⟨s,hp,ht,hl,hr,here⟩ short
    let k := (p+1)/n + 1
    have hk : k ≤ n := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have heq : k*n = p+2 + (n-1-((p+1)%n)) := by
      dsimp [k]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((p+1)/n)]
      have := Nat.mod_add_div (p+1) n
      have := Nat.mod_lt (p+1) hn
      omega
    have bound : p+2 ≤ k*n := by rw [heq]; omega
    have hflat := (tw_flat_iff bound).mpr (by
      intro q hq hqt hle
      by_contra! h
      have := gap q hq hqt (by omega)
      omega)
    exact ⟨k,Nat.succ_pos _,hk,hflat ▸ hps⟩
  · push Not at short
    obtain ⟨lo,hl,hr,hq,hflat⟩ := short
    have hoff := first_multiple_lt_add (lt_of_lt_of_le hn hl) hn
    exact plateau_yields_square hn hq hflat (by omega) (by omega)

end OMA.R_oeis_a237879_R1
