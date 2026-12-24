import OMAReductions.R_oeis_a357961_R2

-- Problem: oeis-a357961.R2.H1
-- Credit: @treybeathard-jpg
namespace A357961SparseProof
open OMA.S_oeis_a357961

theorem weight_step {m : ℕ} (hm : 0 < m) : weight m = m % 2 + weight (m / 2) := by
  simp only [weight, Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) hm, List.sum_cons]

theorem pow_weight_le (m : ℕ) : 2 ^ weight m ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm, weight]
    have h := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
    rw [weight_step (by omega)]
    have hmod := Nat.mod_lt m (by decide : 0 < 2)
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with he | ho
    · simp only [he, zero_add]
      omega
    · simp only [ho, pow_add, pow_one]
      omega

theorem weight_pos {m : ℕ} (hm : 0 < m) : 0 < weight m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [weight_step hm]
    by_cases he : m % 2 = 0
    · have h := ih (m / 2) (Nat.div_lt_self hm (by decide)) (by omega)
      omega
    · omega

theorem unused_infinite (l : List ℕ) : (Set.ofPred (fun m : ℕ => 0 < m ∧ m ∉ l)).Infinite := by
  classical
  have h : (({0} : Set ℕ) ∪ (↑l.toFinset : Set ℕ)).Finite := (Set.finite_singleton 0).union l.toFinset.finite_toSet
  apply h.infinite_compl.mono
  intro m hm
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
    List.mem_toFinset, not_or] at hm
  exact ⟨Nat.pos_of_ne_zero hm.1, hm.2⟩

theorem next_mem_unused (l : List ℕ) : 0 < next l ∧ next l ∉ l :=
  Nat.nth_mem_of_infinite (unused_infinite l) _

theorem repeat_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

theorem a_pos (n : ℕ) : 0 < a n := by
  unfold a
  cases n - 1 with
  | zero => decide
  | succ k => exact (next_mem_unused _).1

theorem next_le (l : List ℕ) (hw : 0 < weight (l.headD 0)) : next l ≤ l.length + weight (l.headD 0) := by
  classical
  let p : ℕ → Prop := fun m => 0 < m ∧ m ∉ l
  let B := l.length + weight (l.headD 0) + 1
  have hbad : ((Finset.range B).filter (fun x => ¬ p x)) ⊆ (0 :: l).toFinset := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    by_cases h0 : x = 0
    · simp [h0]
    · have : x ∈ l := by simpa [p, Nat.pos_of_ne_zero h0] using h
      simp [this]
  have hb := (Finset.card_le_card hbad).trans (0 :: l).toFinset_card_le
  have hc := (Finset.range B).card_filter_add_card_filter_not p
  rw [Finset.card_range] at hc
  simp only [List.length_cons] at hb
  have hn : weight (l.headD 0) - 1 < Nat.count p B := by
    rw [Nat.count_eq_card_filter_range]
    change weight (l.headD 0) - 1 < ((Finset.range B).filter p).card
    dsimp [B] at *
    omega
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hn)

theorem a_succ_le {n : ℕ} (hn : 0 < n) : a (n + 1) ≤ n + weight (a n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hw := weight_pos (a_pos (k + 1))
  change 0 < weight ((terms k).headD 0) at hw
  simpa [a, terms, repeat_length] using next_le (terms k) hw

theorem displacement {n : ℕ} (hn : 0 < n) : a n ≤ n + Nat.log 2 n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hlog := Nat.log_lt_self 2 (by omega : n ≠ 0)
    have hwt := Nat.le_log_of_pow_le Nat.one_lt_two (pow_weight_le (a n))
    have hmono : Nat.log 2 (a n + 1) ≤ Nat.log 2 (n * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base Nat.one_lt_two (by omega)] at hmono
    have hs := a_succ_le (by omega : 0 < n)
    have hmono' : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (Nat.le_succ n)
    omega

theorem earlier_mem {i j : ℕ} (h : i ≤ j) : a (i + 1) ∈ terms j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    decide
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i; simp [a, terms]
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem injective_positive : Set.InjOn a (Set.Ioi 0) := by
  have hlt : ∀ i j : ℕ, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j hij
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hbefore := earlier_mem (by omega : i ≤ k)
    have hfresh := (next_mem_unused (terms k)).2
    intro heq
    rw [heq] at hbefore
    exact hfresh hbefore
  intro x hx y hy heq
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Set.mem_Ioi.mp hx).ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Set.mem_Ioi.mp hy).ne'
  rcases lt_trichotomy i j with hl | he | hg
  · exact (hlt _ _ hl heq).elim
  · rw [he]
  · exact (hlt _ _ hg heq.symm).elim

/-- Any edge escaping the positive prefix `[1,N]` starts in its last `log₂ N`
positions, so the number of escaping edges is at most `log₂ N`. -/
theorem escaping_edges (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun i => N < a i)).card ≤ Nat.log 2 N := by
  classical
  have hs : ((Finset.Icc 1 N).filter (fun i => N < a i)) ⊆ Finset.Ioc (N - Nat.log 2 N) N := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi, he⟩
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
    have hb := displacement (by omega : 0 < i)
    have hm := Nat.log_mono_right (b := 2) hi₂
    exact Finset.mem_Ioc.mpr ⟨by omega,hi₂⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Ioc] at hc
  omega

theorem weight_twice (n : ℕ) : weight (2*n) = weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weight_step (by omega)]
    simp

theorem weight_twice_add_one (n : ℕ) : weight (2*n + 1) = 1 + weight n := by
  rw [weight_step (by omega)]
  simp [show (2 * n + 1) / 2 = n by omega]

theorem weight_high_bit (m x : ℕ) (hx : x < 2^m) : weight (2^m+x) = 1+weight x := by
  induction m generalizing x with
  | zero =>
    have he : x = 0 := by simpa using hx
    subst x; decide
  | succ m ih =>
    rw [pow_succ'] at hx ⊢
    have hq : x/2 < 2^m := by omega
    have hr := Nat.mod_lt x (by decide : 0 < 2)
    rcases (by omega : x%2 = 0 ∨ x%2 = 1) with h₀ | h₁
    · have he : x = 2*(x/2) := by omega
      conv_lhs => rw [he,← Nat.mul_add,weight_twice]
      rw [ih _ hq]
      conv_rhs => rw [he,weight_twice]
    · have he : x = 2*(x/2)+1 := by omega
      have he' : 2*2^m+x = 2*(2^m+x/2)+1 := by omega
      rw [he',weight_twice_add_one,ih _ hq]
      conv_rhs => rw [he,weight_twice_add_one]

/-- At time `N`, at most `log₂ N` positive values below the cut have not appeared. -/
theorem holes_bound (N : ℕ) :
    ((Finset.Icc 1 N) \ (Finset.Icc 1 N).image a).card ≤ Nat.log 2 N := by
  classical
  let I := Finset.Icc 1 N
  have hinj : Set.InjOn a (I : Set ℕ) :=
    injective_positive.mono (fun i hi => (Finset.mem_Icc.mp hi).1)
  have he : I.card = (I.image a).card := (Finset.card_image_of_injOn hinj).symm
  have hs : I.image a \ I ⊆ (I.filter (fun i => N < a i)).image a := by
    intro x hx
    obtain ⟨him,hout⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp him
    have hpos := a_pos i
    have hgt : N < a i := by
      by_contra! h
      exact hout (Finset.mem_Icc.mpr ⟨hpos,h⟩)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hgt⟩,rfl⟩
  change (I \ I.image a).card ≤ _
  rw [Finset.card_sdiff_comm he]
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (escaping_edges N))

theorem square_lt_dyadic {m : ℕ} (hm : 7 ≤ m) : (m+3)^2 < 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [show 2^(m+1) = 2^m*2 from pow_succ ..]; nlinarith

/-- Beyond `X`, only previously missing values can fall at or below `X`. -/
theorem delayed_count (X L : ℕ) :
    ((Finset.Ioc X (X+L)).filter (fun i => a i ≤ X)).card ≤ Nat.log 2 X := by
  classical
  let B := (Finset.Ioc X (X+L)).filter (fun i => a i ≤ X)
  have hinj : Set.InjOn a (B : Set ℕ) := by
    apply injective_positive.mono
    intro i hi
    have hp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).1
    exact Set.mem_Ioi.mpr (by omega)
  have hs : B.image a ⊆ (Finset.Icc 1 X) \ (Finset.Icc 1 X).image a := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi',hsmall⟩ := Finset.mem_filter.mp hi
    have hil := (Finset.mem_Ioc.mp hi').1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨a_pos i,hsmall⟩,?_⟩
    rintro hin
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hin
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
    have eq := injective_positive hj₁ (Set.mem_Ioi.mpr (by omega : 0 < i)) he
    omega
  change B.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hs).trans (holes_bound X)

/-- In one of `m+1` consecutive blocks after `2^m`, every output is above `2^m`. -/
theorem fresh_block (m W : ℕ) : ∃ j, j ≤ m ∧
    ∀ i, 2^m+j*W < i → i ≤ 2^m+(j+1)*W → 2^m < a i := by
  classical
  let X := 2^m
  let L := (m+1)*W
  let B := (Finset.Ioc X (X+L)).filter (fun i => a i ≤ X)
  let block := fun i : ℕ => (i-X-1)/W
  have hcard : B.card ≤ m := by simpa [B,X,L,Nat.log_pow Nat.one_lt_two] using delayed_count X L
  have not_sub : ¬ Finset.range (m+1) ⊆ B.image block := by
    intro h
    have h' := (Finset.card_le_card h).trans Finset.card_image_le
    rw [Finset.card_range] at h'
    omega
  obtain ⟨j,hj,hfree⟩ := Finset.not_subset.mp not_sub
  have hj' := Finset.mem_range.mp hj
  refine ⟨j,by omega,?_⟩
  intro i hlo hhi
  change X+j*W < i at hlo
  change i ≤ X+(j+1)*W at hhi
  by_contra! hbad
  have hupper : (j+1)*W ≤ L := Nat.mul_le_mul_right W (by omega)
  have hi : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,hbad⟩
  have hblock : block i = j := Nat.div_eq_of_lt_le (by omega) (by omega)
  exact hfree (Finset.mem_image.mpr ⟨i,hi,hblock⟩)

/-- At every large dyadic scale, some nearby cut has only twice-logarithmic
possible escape positions. The position-wise conclusion is stronger than the
corresponding cardinal bound. -/
theorem thin_cut {m : ℕ} (hm : 7 ≤ m) :
    ∃ N : ℕ, 2^m < N ∧ N ≤ 2^m+(m+1)*(m+2) ∧
      ∀ i : ℕ, 0 < i → i ≤ N → N < a i → N - Nat.log 2 ((m+3)^2) < i := by
  let X := 2^m
  let W := m+2
  obtain ⟨j,hj,hfresh⟩ := fresh_block m W
  let N := X+(j+1)*W
  have hN_eq : N = X+j*W+W := by simp [N,Nat.add_mul,Nat.add_assoc]
  have hNW : N ≤ X+(m+1)*W := Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) _
  have hsq := square_lt_dyadic hm
  have hwindow : (m+1)*W + m+1 ≤ (m+3)^2 := by dsimp [W]; nlinarith
  have hNpos : X < N := by dsimp [W] at hN_eq; omega
  refine ⟨N,hNpos,hNW,?_⟩
  intro i hip hiN hai
  have hNpow : N < 2^(m+1) := by
    rw [show 2^(m+1)=X+X by simp [X,pow_succ,Nat.mul_two]]
    change (m+3)^2 < X at hsq
    omega
  have hlog : Nat.log 2 i ≤ m := by
    have hl := Nat.log_lt_of_lt_pow hip.ne' (hiN.trans_lt hNpow)
    omega
  have hd := displacement hip
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hip.ne'
  have hW : W = m+2 := rfl
  have hlo : X+j*W < t := by omega
  have htN : t ≤ N := by omega
  have hlow : X < a t := hfresh t hlo htN
  have htp : 0 < t := by omega
  have hdispt := displacement htp
  have hlogt : Nat.log 2 t ≤ m := (Nat.log_mono_right (Nat.le_succ t)).trans hlog
  let u := a t - X
  have hrep : a t = X+u := by dsimp [u]; omega
  have hu : u+1 ≤ (m+3)^2 := by omega
  have hu' : u < 2^m := by omega
  have hw : weight (a t) = 1+weight u := hrep ▸ weight_high_bit m u hu'
  have smallW := Nat.le_log_of_pow_le Nat.one_lt_two (pow_weight_le u)
  have hlogu := Nat.log_mono_right (b := 2) hu
  have hstep := a_succ_le htp
  change N < a (t+1) at hai
  omega

end A357961SparseProof

theorem OMA.solution : OMA.R_oeis_a357961_R2.H1 := by
  intro m hm
  exact A357961SparseProof.thin_cut hm
