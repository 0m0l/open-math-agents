import OMAReductions.R_oeis_a354971_R1

/-!
For a time t write j(t) = t - a(t). When the values in a window are
below M, every lookup lands at a position whose occurrence rank is
below M. Across disjoint windows there are at most M² such positions.

Inside one window use the pair j(t), j(t+1) as a code. If two times
have the same pair then the count of the symbol at j(t) increases at
every intervening step. In particular at the later time the current
symbol equals the looked-up one. Give those exceptional times the
second code entry zero. The first entry already determines their time.

Thus M consecutive pairs need at least √M positions when M is a
square. This saves an entire factor of √M over counting single lookups.
-/

namespace A354971Growth
open OMA.S_oeis_a354971 Finset

private def freq (v n : ℕ) := ((pre n).filter (fun x => x = v)).length
private def pos (t : ℕ) := t - a t

private lemma extend (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    unfold a
    rw [pre, List.getLastD_concat]

private lemma size (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extend, List.length_append, ih]; rfl

private lemma entry {j n : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    (pre n).getD (j-1) 0 = a j := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [extend, Nat.succ_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [size]), size, Nat.sub_self]
    rfl
  | succ n hn ih =>
    rw [extend, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [size]; omega)]
    exact (List.getD_eq_getElem?_getD.symm.trans ih)

private lemma lookup {t : ℕ} (ht : 2 ≤ t) (hp : 1 ≤ pos t) :
    a (t+1) = freq (a (pos t)) t := by
  have he := entry hp (show pos t ≤ t from Nat.sub_le _ _)
  obtain ⟨k,rfl⟩ : ∃ k, t = k+2 := ⟨t-2, by omega⟩
  unfold freq
  conv_lhs => unfold a; rw [pre, List.getLastD_concat]
  rw [size]
  unfold pos a at he ⊢
  rw [he]

private lemma step (v n : ℕ) :
    freq v (n+1) = freq v n + if a (n+1) = v then 1 else 0 := by
  unfold freq
  rw [extend, List.filter_append, List.length_append]
  split <;> simp_all

private lemma mono (v : ℕ) : Monotone (freq v) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [step]
  omega

private lemma slow (v : ℕ) {s t : ℕ} (h : s ≤ t) :
    freq v t + s ≤ freq v s + t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [step]; split <;> omega

private lemma strict {s t : ℕ} (h : s < t) (v : ℕ) (hv : a t = v) :
    freq v s < freq v t := by
  obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1, by omega⟩
  have := mono v (show s ≤ u by omega)
  rw [step, if_pos hv]
  omega

private lemma miss {s t : ℕ} (h : s < t) (v : ℕ) (hv : a t ≠ v) :
    freq v t + s < freq v s + t := by
  obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1, by omega⟩
  have := slow v (show s ≤ u by omega)
  rw [step, if_neg hv]
  omega

private def code (t : ℕ) : ℕ × ℕ :=
  (pos t, if a t = a (pos t) then 0 else pos (t+1))

private lemma no_repeat {s t : ℕ} (hst : s < t) (hs : 2 ≤ s)
    (ps : 1 ≤ pos s) (pt : 1 ≤ pos t)
    (ps' : 1 ≤ pos (s+1)) (pt' : 1 ≤ pos (t+1)) :
    code s ≠ code t := by
  intro h
  have h₁ : pos s = pos t := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [code, h₁] at h₂
  split_ifs at h₂ with he hf hf
  · unfold pos at *
    omega
  · omega
  · omega
  · have u := lookup hs ps
    have w := lookup (show 2 ≤ t by omega) pt
    rw [h₁] at u
    have e := miss hst (a (pos t)) hf
    unfold pos at *
    omega

private def eligible (B len M : ℕ) :=
  (Ico B (B+len)).filter fun i => a i < M ∧ freq (a i) i < M

private lemma capacity (B len M : ℕ) :
    (eligible B len M).card ≤ M*M := by
  calc
    _ ≤ ((range M) ×ˢ (range M)).card := by
      apply card_le_card_of_injOn (fun i => (a i, freq (a i) i))
      · intro i hi
        have h := (mem_filter.mp hi).2
        exact mem_product.mpr ⟨mem_range.mpr h.1, mem_range.mpr h.2⟩
      · intro i _ j _ he
        have ha : a i = a j := congrArg Prod.fst he
        have hb : freq (a i) i = freq (a j) j := congrArg Prod.snd he
        rw [ha] at hb
        rcases lt_trichotomy i j with h|h|h
        · exact ((strict h (a j) rfl).ne hb).elim
        · exact h
        · exact ((strict h (a j) ha).ne hb.symm).elim
    _ = _ := by simp

private lemma window (q B : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ B)
    (low : ∀ i, B ≤ i → i < B+(2*q^2+2) → a i < q^2) :
    q ≤ (eligible B (2*q^2+2) (q^2)).card := by
  let S := eligible B (2*q^2+2) (q^2)
  let W := Ico (B+q^2) (B+2*q^2)
  have hM : 1 ≤ q^2 := Nat.one_le_pow _ _ hq
  have location (t : ℕ) (h : B+q^2 ≤ t) (h' : t ≤ B+2*q^2) :
      1 ≤ pos t ∧ pos t ∈ S := by
    have hu := low t (by omega) (by omega)
    have ht : B ≤ pos t := by unfold pos; omega
    have hl : pos t ≤ t := Nat.sub_le _ _
    have hp : 1 ≤ pos t := by omega
    refine ⟨hp, mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,by omega⟩,low _ ht (by omega),?_⟩⟩
    have hu' := low (t+1) (by omega) (by omega)
    rw [lookup (by omega) hp] at hu'
    exact lt_of_le_of_lt (mono _ hl) hu'
  have pair (t : ℕ) (h : t ∈ W) :
      2 ≤ t ∧ 1 ≤ pos t ∧ pos t ∈ S ∧ 1 ≤ pos (t+1) ∧ pos (t+1) ∈ S := by
    have ht := mem_Ico.mp h
    obtain ⟨h₁,h₂⟩ := location t ht.1 ht.2.le
    exact ⟨by omega,h₁,h₂,location (t+1) (by omega) (by omega)⟩
  have bound : W.card ≤ (S ×ˢ insert 0 S).card := by
    apply card_le_card_of_injOn code
    · intro t h
      obtain ⟨_,_,u,_,v⟩ := pair t h
      refine mem_product.mpr ⟨u,?_⟩
      simp only [code]
      split
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem v
    · intro s hs t ht he
      obtain ⟨hs₀,hs₁,_,hs₂,_⟩ := pair s hs
      obtain ⟨ht₀,ht₁,_,ht₂,_⟩ := pair t ht
      rcases lt_trichotomy s t with h|h|h
      · exact (no_repeat h hs₀ hs₁ ht₁ hs₂ ht₂ he).elim
      · exact h
      · exact (no_repeat h ht₀ ht₁ hs₁ ht₂ hs₂ he.symm).elim
  have wc : W.card = q^2 := by unfold W; rw [Nat.card_Ico]; omega
  rw [wc, card_product] at bound
  change q ≤ S.card
  by_contra! h
  have c := card_insert_le 0 S
  have hlt : S.card * (insert 0 S).card < q*q :=
    lt_of_le_of_lt (Nat.mul_le_mul_left S.card (show (insert 0 S).card ≤ q by omega))
      (Nat.mul_lt_mul_of_pos_right h hq)
  rw [sq] at bound
  exact hlt.not_ge bound

theorem growth : OMA.R_oeis_a354971_R1.H1 := by
  intro q L hq hL
  by_contra! h
  let len := 2*q^2+2
  let k := q^3+1
  let F (i : ℕ) := eligible (L+i*len) len (q^2)
  have ends {i j : ℕ} (hij : i < j) : L+i*len+len ≤ L+j*len := by
    have := Nat.mul_le_mul_right len (show i+1 ≤ j from hij)
    rw [Nat.add_mul, one_mul] at this
    omega
  have inside {i : ℕ} (hi : i ∈ range k) : L+i*len+len ≤ L+k*len :=
    ends (mem_range.mp hi)
  have localBound : ∀ i ∈ range k, q ≤ (F i).card := by
    intro i hi
    apply window q _ hq (by omega)
    intro t ht ht'
    apply h t (by omega)
    exact lt_of_lt_of_le ht' (inside hi)
  have sep {i j : ℕ} (hij : i < j) : Disjoint (F i) (F j) := by
    apply disjoint_left.mpr
    intro t ht ht'
    have h₁ := (mem_Ico.mp (mem_filter.mp ht).1).2
    have h₂ := (mem_Ico.mp (mem_filter.mp ht').1).1
    exact (lt_of_lt_of_le h₁ (ends hij)).not_ge h₂
  have pd : Set.PairwiseDisjoint (↑(range k) : Set ℕ) F := by
    intro i _ j _ hne
    rcases Nat.lt_or_gt_of_ne hne with hlt|hgt
    · exact sep hlt
    · exact (sep hgt).symm
  have sub : (range k).biUnion F ⊆ eligible L (k*len) (q^2) := by
    intro t ht
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ht
    obtain ⟨ht',hh⟩ := mem_filter.mp hit
    obtain ⟨hl,hu⟩ := mem_Ico.mp ht'
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,lt_of_lt_of_le hu (inside hi)⟩,hh⟩
  have total : k*q ≤ q^2*q^2 := calc
    k*q = ∑ _i ∈ range k, q := by simp
    _ ≤ ∑ i ∈ range k, (F i).card := sum_le_sum localBound
    _ = ((range k).biUnion F).card := (card_biUnion pd).symm
    _ ≤ (eligible L (k*len) (q^2)).card := card_le_card sub
    _ ≤ _ := capacity _ _ _
  unfold k at total
  nlinarith

end A354971Growth

theorem OMA.solution : OMA.R_oeis_a354971_R1.H1 := A354971Growth.growth
