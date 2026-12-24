import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1

/-!
An independent set on the cycle uses two ticks per choice. Any occupied
class can be added to a spare set, and two occupied classes can both
be added if they are separated. This gives both required bounds.
-/

open Finset

private lemma rem_cases {L x : ℕ} (hx : x < 2*L) :
    x % L = if x < L then x else x-L := by
  split
  · next h => exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma turn_if {L x y : ℕ} (hx : x < L) (hy : y < L) :
    (x+L-y)%L = if x < y then x+L-y else x-y := by
  rw [rem_cases (by omega)]
  split_ifs <;> omega

private abbrev far (K i j : ℕ) :=
  2 ≤ min ((i+K-j)%K) ((j+K-i)%K)

private lemma far_ne {K i j : ℕ} (h : far K i j) : i ≠ j := by
  rintro rfl
  simp [far] at h

private lemma far_symm {K i j : ℕ} (h : far K i j) : far K j i := by
  unfold far at *
  rwa [min_comm]

private def spaced (K : ℕ) (X : Finset ℕ) :=
  (∀ i ∈ X, i < K) ∧ (∀ i ∈ X, ∀ j ∈ X, i ≠ j → far K i j)

private lemma add_tick {K a : ℕ} {X : Finset ℕ} (h : spaced K X)
    (ha : a < K) (f : ∀ i ∈ X, far K i a) :
    spaced K (insert a X) ∧ (insert a X).card = X.card + 1 := by
  have hn : a ∉ X := fun he => far_ne (f a he) rfl
  refine ⟨⟨?_,?_⟩, card_insert_of_notMem hn⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|e
    · exact ha
    · exact h.1 i e
  · intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|e
    · rcases mem_insert.mp hj with rfl|d
      · exact (ne rfl).elim
      · exact far_symm (f j d)
    · rcases mem_insert.mp hj with rfl|d
      · exact f i e
      · exact h.2 i e j d ne

private lemma pack_bound {K : ℕ} (hk : 9 ≤ K) {X : Finset ℕ} (h : spaced K X) :
    2*X.card ≤ K := by
  let f (i : ℕ) := (i+1)%K
  have form (i) (hi : i ∈ X) : f i = if i+1<K then i+1 else i+1-K :=
    rem_cases (by have := h.1 i hi; omega)
  have size : (X.image f).card = X.card := by
    apply card_image_of_injOn
    intro i hi j hj eq
    have := h.1 i hi
    have := h.1 j hj
    rw [form i hi, form j hj] at eq
    split_ifs at eq <;> omega
  have dis : Disjoint X (X.image f) := by
    apply Finset.disjoint_left.mpr
    intro i hi e
    obtain ⟨j,hj,ej⟩ := mem_image.mp e
    have bi := h.1 i hi
    have bj := h.1 j hj
    rw [form j hj] at ej
    have ne : i ≠ j := by split_ifs at ej <;> omega
    have q := h.2 i hi j hj ne
    unfold far at q
    rw [turn_if bi bj] at q
    split_ifs at ej q <;> omega
  have sub : X ∪ X.image f ⊆ range K := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with e|e
    · exact h.1 i e
    · obtain ⟨j,_,rfl⟩ := mem_image.mp e
      exact Nat.mod_lt _ (by omega)
  have le := card_le_card sub
  rw [card_union_of_disjoint dis, size, card_range] at le
  omega

private lemma close_turn {K p q : ℕ} (hk : 9 ≤ K) (hp : p < 2*K) (hq : q < 2*K)
    (h : ¬ far K (p%K) (q%K))
    (a : 2 ≤ (q+2*K-p)%(2*K)) (b : (q+2*K-p)%(2*K)+2 ≤ 2*K) :
    K ≤ (q+2*K-p)%(2*K)+1 ∧ (q+2*K-p)%(2*K) ≤ K+1 := by
  have u := Nat.mod_lt p (show 0 < K by omega)
  have v := Nat.mod_lt q (show 0 < K by omega)
  unfold far at h
  rw [turn_if u v, turn_if v u, rem_cases hp, rem_cases hq] at h
  simp only [turn_if hq hp] at a b ⊢
  split_ifs at h a b ⊢ <;> omega

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1.H1 := by
  intro n N K e hn d P size bd opp v hv
  have hk : 9 ≤ K := by omega
  let S := (((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)))
  have non : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨X,hx,he⟩ := exists_mem_eq_sup S non card
  obtain ⟨sub,sep⟩ := mem_filter.mp hx
  have free (i) (hi : i ∈ X) := mem_filter.mp (mem_powerset.mp sub hi)
  have sx : spaced K X := ⟨fun i hi => mem_range.mp (free i hi).1, sep⟩
  have insert_one (w) (hw : w ∈ P) (ne : w ≠ v) :=
    add_tick sx (Nat.mod_lt (d v w) (show 0 < K by omega))
      (fun i hi => (free i hi).2 w hw ne)
  have other : ∃ w ∈ P, w ≠ v := by
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp size
    by_cases av : a = v
    · exact ⟨b,hb,by rw [← av]; exact ab.symm⟩
    · exact ⟨a,ha,av⟩
  obtain ⟨w,hw,ne⟩ := other
  have u := pack_bound hk (insert_one w hw ne).1
  rw [(insert_one w hw ne).2] at u
  change S.sup card ≤ n-2 ∧ (n-2 ≤ S.sup card → _)
  rw [he]
  refine ⟨by omega, ?_⟩
  intro high y hy z hz vy vz
  dsimp only
  apply close_turn hk (bd y hy v hv) (bd v hv z hz)
  have proj : d y v % K = d v y % K := by
    rcases opp v hv y hy vy with h|h
    · rw [← h, Nat.add_mod_right]
    · rw [← h, Nat.add_mod_right]
  rw [proj]
  intro f
  obtain ⟨sy,cy⟩ := insert_one y hy vy.symm
  have ff (i) (hi : i ∈ insert (d v y % K) X) : far K i (d v z % K) := by
    rcases mem_insert.mp hi with rfl|hi
    · exact f
    · exact (free i hi).2 z hz vz.symm
  obtain ⟨sz,cz⟩ := add_tick sy (Nat.mod_lt _ (by omega)) ff
  have bad := pack_bound hk sz
  rw [cz,cy] at bad
  omega
