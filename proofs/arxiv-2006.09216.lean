import OMAStatements.S_arxiv_2006_09216
import Mathlib

def A2006G (g : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, x :: l => a ≤ x ∧ A2006G g (x + g) l

def A2006up : ℕ → List ℕ → List ℕ
  | _, [] => []
  | j, x :: l => (x + j) :: A2006up (j + 2) l

def A2006dn : ℕ → List ℕ → List ℕ
  | _, [] => []
  | j, x :: l => (x - j) :: A2006dn (j + 2) l

def A2006Q : ℕ → ℕ → ℕ
  | _, 0 => 0
  | j, n + 1 => j + A2006Q (j + 2) n

theorem A2006G_iff (g : ℕ) (l : List ℕ) : ∀ a, A2006G g a l ↔
    (l.Pairwise (fun x y => x + g ≤ y) ∧ ∀ x ∈ l, a ≤ x) := by
  induction l with
  | nil => intro a; simp [A2006G]
  | cons x l ih =>
    intro a
    simp only [A2006G, ih, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h3, h2⟩, h1, fun y hy => by have := h3 y hy; omega⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, h2, h1⟩

theorem A2006up_G (D : List ℕ) : ∀ a j b, b ≤ a + j → A2006G 0 a D →
    A2006G 2 b (A2006up j D) := by
  induction D with
  | nil => intros; simp [A2006up, A2006G]
  | cons x l ih =>
    intro a j b hb h
    simp only [A2006G, A2006up, Nat.add_zero] at h ⊢
    exact ⟨by omega, ih x (j + 2) (x + j + 2) (by omega) h.2⟩

theorem A2006dn_G (L : List ℕ) : ∀ b j, j ≤ b → A2006G 2 b L →
    A2006G 0 (b - j) (A2006dn j L) ∧ A2006up j (A2006dn j L) = L := by
  induction L with
  | nil => intros; simp [A2006up, A2006dn, A2006G]
  | cons x l ih =>
    intro b j hj h
    simp only [A2006G, A2006up, A2006dn, Nat.add_zero] at h ⊢
    have h2 := ih (x + 2) (j + 2) (by omega) h.2
    have e : x + 2 - (j + 2) = x - j := by omega
    rw [e] at h2
    refine ⟨⟨by omega, h2.1⟩, ?_⟩
    rw [h2.2]
    congr 1
    omega

theorem A2006dn_up (D : List ℕ) : ∀ j, A2006dn j (A2006up j D) = D := by
  induction D with
  | nil => intro j; simp [A2006up, A2006dn]
  | cons x l ih => intro j; simp [A2006up, A2006dn, ih]

theorem A2006len_up (D : List ℕ) : ∀ j, (A2006up j D).length = D.length := by
  induction D with
  | nil => intro j; simp [A2006up]
  | cons x l ih => intro j; simp [A2006up, ih]

theorem A2006len_dn (D : List ℕ) : ∀ j, (A2006dn j D).length = D.length := by
  induction D with
  | nil => intro j; simp [A2006dn]
  | cons x l ih => intro j; simp [A2006dn, ih]

theorem A2006sum_up (D : List ℕ) : ∀ j, (A2006up j D).sum = D.sum + A2006Q j D.length := by
  induction D with
  | nil => intro j; simp [A2006up, A2006Q]
  | cons x l ih => intro j; simp only [A2006up, List.sum_cons, ih, List.length_cons, A2006Q]; ring

theorem A2006Q_eq (n : ℕ) : ∀ j, A2006Q j n = n * j + n * (n - 1) := by
  induction n with
  | zero => intro j; simp [A2006Q]
  | succ n ih =>
    intro j
    rw [A2006Q, ih]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring

theorem A2006sum_add (c : ℕ) (D : List ℕ) : (D.map (· + c)).sum = D.sum + D.length * c := by
  induction D with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem A2006sum_sub (c : ℕ) (D : List ℕ) (h : ∀ x ∈ D, c ≤ x) :
    (D.map (· - c)).sum + D.length * c = D.sum := by
  induction D with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    have : (x - c) + c = x := Nat.sub_add_cancel h1
    nlinarith

theorem A2006noc (l : List ℕ) (h : l.Pairwise (fun a b => a + 2 ≤ b)) :
    ∀ x ∈ l, x + 1 ∉ l := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.pairwise_cons] at h
    intro x hx hx1
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases List.mem_cons.1 hx1 with h1 | h1
      · omega
      · have := h.1 _ h1; omega
    · rcases List.mem_cons.1 hx1 with h1 | h1
      · have := h.1 _ hx; omega
      · exact ih h.2 x hx h1

theorem A2006sort_self (L : List ℕ) (h : L.Pairwise (fun a b => a ≤ b)) :
    Multiset.sort (L : Multiset ℕ) (fun a b => a ≤ b) = L := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

def A2006mk {n : ℕ} (L : List ℕ) (h1 : ∀ x ∈ L, 0 < x) (h2 : L.sum = n) : n.Partition where
  parts := (L : Multiset ℕ)
  parts_pos := fun hx => h1 _ (by simpa using hx)
  parts_sum := by simpa using h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_09216.main := by
  intro n m k i hk hi
  unfold OMA.S_arxiv_2006_09216.c OMA.S_arxiv_2006_09216.b
  obtain ⟨s, hs⟩ : ∃ s, s = k + 2 - i := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have hCside : ∀ p : n.Partition, (Multiset.card p.parts = m ∧ ∀ x ∈ p.parts, m + k - i < x) →
      A2006G 0 (s + (m - 1)) (p.parts.sort (· ≤ ·)) ∧ (p.parts.sort (· ≤ ·)).length = m := by
    intro p ⟨h1, h2⟩
    refine ⟨(A2006G_iff 0 _ _).2 ⟨?_, ?_⟩, by rw [Multiset.length_sort, h1]⟩
    · exact (Multiset.pairwise_sort p.parts (· ≤ ·)).imp (fun h => by omega)
    · intro x hx
      rw [Multiset.mem_sort] at hx
      have h3 := h2 x hx
      have h4 : 0 < Multiset.card p.parts := Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩
      rcases hi with rfl | rfl <;> omega
  have hBside : ∀ p : n.Partition, (Multiset.card p.parts = m ∧ (∀ x ∈ p.parts, k ≤ x) ∧
      p.parts.count k ≤ i - 1 ∧ p.parts.Nodup ∧ ∀ x ∈ p.parts, x + 1 ∉ p.parts) →
      A2006G 2 s (p.parts.sort (· ≤ ·)) ∧ (p.parts.sort (· ≤ ·)).length = m := by
    intro p ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(A2006G_iff 2 _ _).2 ⟨?_, ?_⟩, by rw [Multiset.length_sort, h1]⟩
    · have hnd : (p.parts.sort (· ≤ ·)).Nodup := by
        rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact h4
      refine ((Multiset.pairwise_sort p.parts (· ≤ ·)).and hnd).imp_of_mem ?_
      intro a b ha hb ⟨hab, hne⟩
      rw [Multiset.mem_sort] at ha hb
      have : b ≠ a + 1 := fun e => h5 a ha (e ▸ hb)
      omega
    · intro x hx
      rw [Multiset.mem_sort] at hx
      have := h2 x hx
      rcases hi with rfl | rfl
      · have hk0 : Multiset.count k p.parts = 0 := by omega
        have : x ≠ k := fun e => (Multiset.count_eq_zero.1 hk0) (e ▸ hx)
        omega
      · omega
  have fC : ∀ C : List ℕ, A2006G 0 (s + (m - 1)) C → C.length = m →
      A2006G 2 s (A2006up 0 (C.map (· - (m - 1)))) ∧
      (A2006up 0 (C.map (· - (m - 1)))).length = m ∧
      (A2006up 0 (C.map (· - (m - 1)))).sum = C.sum := by
    intro C hG hl
    have hD : A2006G 0 s (C.map (· - (m - 1))) := by
      rw [A2006G_iff] at hG ⊢
      refine ⟨List.pairwise_map.2 (hG.1.imp (fun h => by omega)), ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := hG.2 y hy; omega
    refine ⟨A2006up_G _ s 0 s (by omega) hD, by rw [A2006len_up, List.length_map, hl], ?_⟩
    rw [A2006sum_up, A2006Q_eq, List.length_map, hl, ← A2006sum_sub (m - 1) C
      (fun x hx => by have := ((A2006G_iff _ _ _).1 hG).2 x hx; omega), hl]
    ring
  have fB : ∀ L : List ℕ, A2006G 2 s L → L.length = m →
      A2006G 0 (s + (m - 1)) ((A2006dn 0 L).map (· + (m - 1))) ∧
      ((A2006dn 0 L).map (· + (m - 1))).length = m ∧
      ((A2006dn 0 L).map (· + (m - 1))).sum = L.sum ∧ A2006up 0 (A2006dn 0 L) = L := by
    intro L hG hl
    obtain ⟨h1, h2⟩ := A2006dn_G L s 0 (by omega) hG
    rw [Nat.sub_zero] at h1
    refine ⟨?_, by rw [List.length_map, A2006len_dn, hl], ?_, h2⟩
    · rw [A2006G_iff] at h1 ⊢
      refine ⟨List.pairwise_map.2 (h1.1.imp (fun h => by omega)), ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := h1.2 y hy; omega
    · conv_rhs => rw [← h2]
      rw [A2006sum_add, A2006sum_up, A2006Q_eq, A2006len_dn, hl]; ring
  have pos2 : ∀ L, A2006G 2 s L → ∀ x ∈ L, 0 < x := fun L h x hx => by
    have := ((A2006G_iff _ _ _).1 h).2 x hx; omega
  have pos0 : ∀ L, A2006G 0 (s + (m - 1)) L → ∀ x ∈ L, 0 < x := fun L h x hx => by
    have := ((A2006G_iff _ _ _).1 h).2 x hx; omega
  have memB : ∀ L : List ℕ, A2006G 2 s L → L.length = m →
      (Multiset.card (L : Multiset ℕ) = m ∧ (∀ x ∈ (L : Multiset ℕ), k ≤ x) ∧
        (L : Multiset ℕ).count k ≤ i - 1 ∧ (L : Multiset ℕ).Nodup ∧
        ∀ x ∈ (L : Multiset ℕ), x + 1 ∉ (L : Multiset ℕ)) := by
    intro L hG hl
    rw [A2006G_iff] at hG
    have hnd : (L : Multiset ℕ).Nodup := Multiset.coe_nodup.2 (hG.1.imp (fun h => by omega))
    refine ⟨by rw [Multiset.coe_card, hl], fun x hx => ?_, ?_, hnd, fun x hx => ?_⟩
    · have := hG.2 x (Multiset.mem_coe.1 hx); omega
    · rcases hi with rfl | rfl
      · have : Multiset.count k (L : Multiset ℕ) = 0 := Multiset.count_eq_zero.2
          (fun hx => by have := hG.2 k (Multiset.mem_coe.1 hx); omega)
        omega
      · exact Multiset.nodup_iff_count_le_one.1 hnd k
    · rw [Multiset.mem_coe] at hx ⊢
      exact A2006noc L hG.1 x hx
  have memC : ∀ C : List ℕ, A2006G 0 (s + (m - 1)) C → C.length = m →
      (Multiset.card (C : Multiset ℕ) = m ∧ ∀ x ∈ (C : Multiset ℕ), m + k - i < x) := by
    intro C hG hl
    refine ⟨by rw [Multiset.coe_card, hl], fun x hx => ?_⟩
    have := ((A2006G_iff _ _ _).1 hG).2 x (Multiset.mem_coe.1 hx)
    rcases hi with rfl | rfl <;> omega
  have sumS : ∀ p : n.Partition, (p.parts.sort (· ≤ ·)).sum = n := fun p => by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  refine Finset.card_bij'
    (fun p hp => A2006mk (A2006up 0 ((p.parts.sort (· ≤ ·)).map (· - (m - 1))))
      (pos2 _ (fC _ (hCside p (Finset.mem_filter.1 hp).2).1
        (hCside p (Finset.mem_filter.1 hp).2).2).1)
      ((fC _ (hCside p (Finset.mem_filter.1 hp).2).1
        (hCside p (Finset.mem_filter.1 hp).2).2).2.2.trans (sumS p)))
    (fun q hq => A2006mk ((A2006dn 0 (q.parts.sort (· ≤ ·))).map (· + (m - 1)))
      (pos0 _ (fB _ (hBside q (Finset.mem_filter.1 hq).2).1
        (hBside q (Finset.mem_filter.1 hq).2).2).1)
      ((fB _ (hBside q (Finset.mem_filter.1 hq).2).1
        (hBside q (Finset.mem_filter.1 hq).2).2).2.2.1.trans (sumS q))) ?_ ?_ ?_ ?_
  · intro p hp
    have h := hCside p (Finset.mem_filter.1 hp).2
    have h' := fC _ h.1 h.2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, memB _ h'.1 h'.2.1⟩
  · intro q hq
    have h := hBside q (Finset.mem_filter.1 hq).2
    have h' := fB _ h.1 h.2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, memC _ h'.1 h'.2.1⟩
  · intro p hp
    have h := hCside p (Finset.mem_filter.1 hp).2
    have h' := fC _ h.1 h.2
    apply Nat.Partition.ext
    dsimp only [A2006mk]
    rw [A2006sort_self _ (((A2006G_iff _ _ _).1 h'.1).1.imp (fun h => by omega)), A2006dn_up,
      List.map_map]
    conv_rhs => rw [← Multiset.sort_eq p.parts (· ≤ ·), ← List.map_id (p.parts.sort (· ≤ ·))]
    congr 1
    apply List.map_congr_left
    intro x hx
    have := ((A2006G_iff _ _ _).1 h.1).2 x hx
    simp only [Function.comp_apply, id_eq]
    omega
  · intro q hq
    have h := hBside q (Finset.mem_filter.1 hq).2
    have h' := fB _ h.1 h.2
    apply Nat.Partition.ext
    dsimp only [A2006mk]
    rw [A2006sort_self _ (((A2006G_iff _ _ _).1 h'.1).1.imp (fun h => by omega)), List.map_map]
    have e : List.map ((fun x => x - (m - 1)) ∘ fun x => x + (m - 1))
        (A2006dn 0 (q.parts.sort (· ≤ ·))) = A2006dn 0 (q.parts.sort (· ≤ ·)) := by
      conv_rhs => rw [← List.map_id (A2006dn 0 (q.parts.sort (· ≤ ·)))]
      apply List.map_congr_left
      intro x hx
      simp
    rw [e, h'.2.2.2, Multiset.sort_eq]
