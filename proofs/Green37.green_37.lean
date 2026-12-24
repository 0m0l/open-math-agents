import FormalConjectures.GreensOpenProblems.«37»

/-!
An exact value by a finite-state recurrence. Compress the line by retaining only
unit edges lying in the N steps to the right of an occupied point. Then scan a
bounded window, storing the occupied positions within one progression span of
the scan and the differences not yet seen. Histories with the same mask of
recent positions, remaining differences, and budget share a recurrence state.
The answer is the sum of the zero-count indicators for the budget states.
-/

namespace OMA
open Finset
open scoped BigOperators

lemma contains_iff (A : Finset ℕ) {k d : ℕ} (hd : 0 < d) :
    Set.ContainsAP (A : Set ℕ) k d ↔ ∃ a : ℕ, ∀ i < k, a + i * d ∈ A := by
  constructor
  · rintro ⟨a, B, hBA, _, hB⟩
    refine ⟨a, fun i hi => hBA ?_⟩
    rw [hB]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ((range k).image (fun i => a + i * d) : Set ℕ), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact ha i (mem_range.mp hi)
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
        card_image_of_injective, card_range]
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    · ext x; simp

def shortEdges (A : Finset ℕ) (N : ℕ) : Finset ℕ :=
  A.biUnion fun a => (range N).image fun i => a + i

def rankAt (E : Finset ℕ) (x : ℕ) : ℕ := (E.filter (· < x)).card

lemma shortEdges_card (A : Finset ℕ) (N : ℕ) : (shortEdges A N).card ≤ N * A.card := by
  unfold shortEdges
  calc
    _ ≤ ∑ a ∈ A, ((range N).image fun i => a + i).card := card_biUnion_le
    _ ≤ ∑ _a ∈ A, N := sum_le_sum (fun _ _ => card_image_le.trans_eq (card_range N))
    _ = _ := by simp [Nat.mul_comm]

lemma rankAt_add (A : Finset ℕ) {N x d : ℕ} (hx : x ∈ A) (hd : d ≤ N) :
    rankAt (shortEdges A N) (x + d) = rankAt (shortEdges A N) x + d := by
  let E := shortEdges A N
  let I := (range d).image (fun i => x + i)
  have hI (y : ℕ) : y ∈ I ↔ x ≤ y ∧ y < x + d := by
    change y ∈ (range d).image (fun i => x + i) ↔ _
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro hy; exact ⟨y - x, by omega, by omega⟩
  have hU : E.filter (· < x + d) = E.filter (· < x) ∪ I := by
    ext y
    simp only [mem_filter, mem_union, hI]
    have hyE : x ≤ y → y < x + d → y ∈ E := by
      intro hxy hyd
      change y ∈ shortEdges A N
      exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨y - x, mem_range.mpr (by omega), by omega⟩⟩
    grind
  have hD : Disjoint (E.filter (· < x)) I := by
    rw [disjoint_left]
    intro y hy hiy
    have := (mem_filter.mp hy).2
    have := ((hI y).mp hiy).1
    omega
  have hC : I.card = d := by
    dsimp [I]
    rw [card_image_of_injective, card_range]
    exact fun _ _ => Nat.add_left_cancel
  change (E.filter (· < x + d)).card = (E.filter (· < x)).card + d
  rw [hU, card_union_of_disjoint hD, hC]

lemma compress (A : Finset ℕ) (N k : ℕ) (hA : Green37.IsAPCover (A : Set ℕ) N k) :
    ∃ B : Finset ℕ, B.card ≤ A.card ∧ B ⊆ range (N * A.card + 1) ∧
      Green37.IsAPCover (B : Set ℕ) N k := by
  let f := rankAt (shortEdges A N)
  refine ⟨A.image f, card_image_le, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((card_filter_le _ _).trans (shortEdges_card A N))
  · intro d hd
    obtain ⟨a, ha⟩ := (contains_iff A hd.1).mp (hA d hd)
    refine (contains_iff _ hd.1).mpr ⟨f a, ?_⟩
    have hf (i : ℕ) (hi : i < k) : f (a + i * d) = f a + i * d := by
      induction i with
      | zero => simp
      | succ i ih =>
        dsimp only [f] at *
        rw [Nat.succ_mul, ← Nat.add_assoc, rankAt_add A (ha i (by omega)) hd.2,
          ih (by omega), Nat.add_assoc]
    intro i hi
    exact mem_image.mpr ⟨a + i * d, ha i hi, hf i hi⟩

def dirs (N : ℕ) : Finset ℕ := (range (N+1)).filter (0 < ·)

def hit (k d : ℕ) (P : Finset ℕ) (z : ℕ) : Prop :=
  ∀ j : Fin (k+1), (j : ℕ) * d ≤ z ∧ z - (j : ℕ) * d ∈ P

instance (k d : ℕ) (P : Finset ℕ) (z : ℕ) : Decidable (hit k d P z) :=
  inferInstanceAs (Decidable (∀ j : Fin (k+1), (j : ℕ) * d ≤ z ∧ z - (j : ℕ) * d ∈ P))

def trim (L x : ℕ) (P : Finset ℕ) : Finset ℕ := P.filter (fun a => x ≤ a + L)

-- Count accepting paths with at most b further selections.
def ways (L k : ℕ) : ℕ → ℕ → Finset ℕ → Finset ℕ → ℕ → ℕ
  | 0, _, _, D, _ => if D = ∅ then 1 else 0
  | t+1, x, P, D, b =>
      ways L k t (x+1) (trim L (x+1) P) D b +
      match b with
      | 0 => 0
      | c+1 => ways L k t (x+1) (trim L (x+1) (insert x P))
          (D.filter (fun d => ¬ hit k d (insert x P) x)) c

def window (N k : ℕ) : ℕ := N * (k * N + 1) + 1
end OMA

open scoped BigOperators

def OMA.answer : ℕ → ℕ → ℕ := fun N k =>
  if k = 0 then 0 else ∑ b ∈ Finset.range (k*N+1),
    1 / (1 + OMA.ways ((k-1)*N) (k-1) (OMA.window N k) 0 ∅ (OMA.dirs N) b)

namespace OMA
open Finset

lemma hit_iff (k d : ℕ) (P : Finset ℕ) (z : ℕ) :
    hit k d P z ↔ ∃ a, z = a + k*d ∧ ∀ i < k+1, a + i*d ∈ P := by
  constructor
  · intro H
    have hk : k*d ≤ z := (H ⟨k, by omega⟩).1
    refine ⟨z-k*d, by omega, ?_⟩
    intro i hi
    have hh : z - (k-i)*d ∈ P := (H ⟨k-i, by omega⟩).2
    rw [Nat.sub_mul] at hh
    have hle := Nat.mul_le_mul_right d (show i ≤ k by omega)
    have he : z - k*d + i*d = z - (k*d-i*d) := by omega
    rwa [he]
  · rintro ⟨a, rfl, ha⟩ j
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    have hle := Nat.mul_le_mul_right d hj
    refine ⟨by omega, ?_⟩
    have he : a + k*d - (j : ℕ)*d = a + (k-(j : ℕ))*d := by rw [Nat.sub_mul]; omega
    rw [he]
    exact ha _ (by omega)

lemma hit_trim {L x z k d : ℕ} {P S : Finset ℕ} (hz : x ≤ z) (hL : k*d ≤ L) :
    hit k d (trim L x P ∪ S) z ↔ hit k d (P ∪ S) z := by
  unfold hit
  constructor
  · intro H j
    obtain ⟨hj, hmem⟩ := H j
    exact ⟨hj, mem_union.mpr ((mem_union.mp hmem).imp (fun h => (mem_filter.mp h).1) id)⟩
  · intro H j
    obtain ⟨hj, hmem⟩ := H j
    have hle := Nat.mul_le_mul_right d (Nat.le_of_lt_succ j.isLt)
    exact ⟨hj, mem_union.mpr ((mem_union.mp hmem).imp (fun h => mem_filter.mpr ⟨h, by omega⟩) id)⟩

lemma hit_here {x k d : ℕ} {Q S : Finset ℕ} (hs : ∀ z ∈ S, x < z) :
    hit k d (Q ∪ S) x ↔ hit k d Q x := by
  constructor
  · intro H j
    obtain ⟨hj, hm⟩ := H j
    refine ⟨hj, (mem_union.mp hm).resolve_right ?_⟩
    intro hs'
    have := hs _ hs'
    omega
  · intro H j
    exact ⟨(H j).1, mem_union_left _ (H j).2⟩

def Future (k t x : ℕ) (P D : Finset ℕ) (b : ℕ) (S : Finset ℕ) : Prop :=
  (∀ z ∈ S, x ≤ z ∧ z < x+t) ∧ S.card ≤ b ∧
    ∀ d ∈ D, ∃ z ∈ S, hit k d (P ∪ S) z

lemma skip_spec {L k t x b : ℕ} {P D : Finset ℕ} (hD : ∀ d ∈ D, k*d ≤ L) :
    (∃ S, Future k (t+1) x P D b S ∧ x ∉ S) ↔
      ∃ S, Future k t (x+1) (trim L (x+1) P) D b S := by
  constructor
  · rintro ⟨S, ⟨hw, hc, hh⟩, hnot⟩
    have hw' : ∀ z ∈ S, x+1 ≤ z ∧ z < x+1+t := by
      intro z hz
      have := hw z hz
      have hne : z ≠ x := fun he => hnot (he ▸ hz)
      omega
    refine ⟨S, hw', hc, ?_⟩
    intro d hd
    obtain ⟨z, hz, hhit⟩ := hh d hd
    exact ⟨z, hz, (hit_trim (hw' z hz).1 (hD d hd)).mpr hhit⟩
  · rintro ⟨S, hw, hc, hh⟩
    refine ⟨S, ⟨?_, hc, ?_⟩, fun hx => by have := hw x hx; omega⟩
    · intro z hz
      have := hw z hz
      omega
    · intro d hd
      obtain ⟨z, hz, hhit⟩ := hh d hd
      exact ⟨z, hz, (hit_trim (hw z hz).1 (hD d hd)).mp hhit⟩

lemma take_spec {L k t x b : ℕ} {P D S : Finset ℕ} (hD : ∀ d ∈ D, k*d ≤ L)
    (hS : ∀ z ∈ S, x < z) :
    Future k (t+1) x P D (b+1) (insert x S) ↔
      Future k t (x+1) (trim L (x+1) (insert x P))
        (D.filter (fun d => ¬ hit k d (insert x P) x)) b S := by
  have hnot : x ∉ S := fun hx => (Nat.lt_irrefl x) (hS x hx)
  have hU : P ∪ insert x S = insert x P ∪ S := by
    ext z
    simp only [mem_union, mem_insert]
    tauto
  unfold Future
  rw [hU, card_insert_of_notMem hnot]
  constructor
  · rintro ⟨hw, hc, hh⟩
    refine ⟨?_, by omega, ?_⟩
    · intro z hz
      have := hw z (mem_insert_of_mem hz)
      have := hS z hz
      omega
    · intro d hd
      obtain ⟨hmem, hn⟩ := mem_filter.mp hd
      obtain ⟨z, hz, hp⟩ := hh d hmem
      rcases mem_insert.mp hz with rfl | hz'
      · exact (hn ((hit_here hS).mp hp)).elim
      · exact ⟨z, hz', (hit_trim (hS z hz') (hD d hmem)).mpr hp⟩
  · rintro ⟨hw, hc, hh⟩
    refine ⟨?_, by omega, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · omega
      · have := hw z hz'
        omega
    · intro d hd
      by_cases hhx : hit k d (insert x P) x
      · exact ⟨x, mem_insert_self _ _, (hit_here hS).mpr hhx⟩
      · obtain ⟨z, hz, hp⟩ := hh d (mem_filter.mpr ⟨hd, hhx⟩)
        exact ⟨z, mem_insert_of_mem hz, (hit_trim (hS z hz) (hD d hd)).mp hp⟩

lemma ways_spec (L k t x : ℕ) (P D : Finset ℕ) (b : ℕ) (hD : ∀ d ∈ D, k*d ≤ L) :
    0 < ways L k t x P D b ↔ ∃ S, Future k t x P D b S := by
  induction t generalizing x P D b with
  | zero =>
    have hbase : (∃ S, Future k 0 x P D b S) ↔ D = ∅ := by
      constructor
      · rintro ⟨S, hw, _, H⟩
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨z, hz, _⟩ := H d hd
        have := hw z hz
        omega
      · rintro rfl
        exact ⟨∅, by simp [Future]⟩
    rw [hbase, ways]
    split <;> simp_all
  | succ t ih =>
    rw [ways.eq_def, show ∀ u v : ℕ, 0 < u+v ↔ 0 < u ∨ 0 < v by omega]
    rw [ih _ _ _ _ hD, ← skip_spec hD]
    have htake :
        0 < (match b with
             | 0 => 0
             | c+1 => ways L k t (x+1) (trim L (x+1) (insert x P))
                 (D.filter (fun d => ¬ hit k d (insert x P) x)) c) ↔
          ∃ S, Future k (t+1) x P D b S ∧ x ∈ S := by
      cases b with
      | zero =>
        simp only [lt_irrefl, false_iff]
        rintro ⟨S, ⟨_, hc, _⟩, hx⟩
        have := card_pos.mpr ⟨x, hx⟩
        omega
      | succ b =>
        rw [ih _ _ _ _ (fun d hd => hD d (mem_filter.mp hd).1)]
        constructor
        · rintro ⟨S, hs⟩
          have hxs : ∀ z ∈ S, x < z := fun z hz => (hs.1 z hz).1
          exact ⟨insert x S, (take_spec hD hxs).mpr hs, mem_insert_self _ _⟩
        · rintro ⟨S, hs, hx⟩
          have hxs : ∀ z ∈ S.erase x, x < z := by
            intro z hz
            obtain ⟨hne, hm⟩ := mem_erase.mp hz
            have := hs.1 z hm
            omega
          exact ⟨S.erase x, (take_spec hD hxs).mp (by rwa [insert_erase hx])⟩
    rw [htake]
    constructor
    · rintro (⟨S, hs, _⟩ | ⟨S, hs, _⟩) <;> exact ⟨S, hs⟩
    · rintro ⟨S, hs⟩
      by_cases hmem : x ∈ S
      · exact Or.inr ⟨S, hs, hmem⟩
      · exact Or.inl ⟨S, hs, hmem⟩

lemma mem_dirs {N d : ℕ} : d ∈ dirs N ↔ 1 ≤ d ∧ d ≤ N := by
  simp [dirs]
  omega

lemma ways_initial (N k b : ℕ) (hb : b ≤ (k+1)*N+1) :
    0 < ways (k*N) k (window N (k+1)) 0 ∅ (dirs N) b ↔
      ∃ A : Finset ℕ, A.card ≤ b ∧ Green37.IsAPCover (A : Set ℕ) N (k+1) := by
  rw [ways_spec _ _ _ _ _ _ _ (fun d hd => Nat.mul_le_mul_left k (mem_dirs.mp hd).2)]
  constructor
  · rintro ⟨S, _, hc, hh⟩
    refine ⟨S, hc, fun d hd => (contains_iff S hd.1).mpr ?_⟩
    obtain ⟨z, _, hz⟩ := hh d (mem_dirs.mpr hd)
    obtain ⟨a, _, ha⟩ := (hit_iff k d S z).mp (by simpa using hz)
    exact ⟨a, ha⟩
  · rintro ⟨A, hc, hA⟩
    obtain ⟨B, hcB, hB, hBc⟩ := compress A N (k+1) hA
    refine ⟨B, ?_, hcB.trans hc, ?_⟩
    · intro z hz
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [zero_add]
      exact (mem_range.mp (hB hz)).trans_le
        (Nat.add_le_add_right (Nat.mul_le_mul_left N (hc.trans hb)) 1)
    · intro d hd
      obtain ⟨a, ha⟩ := (contains_iff B (mem_dirs.mp hd).1).mp (hBc d (mem_dirs.mp hd))
      refine ⟨a+k*d, ha k (by omega), (hit_iff _ _ _ _).mpr ⟨a, rfl, ?_⟩⟩
      simpa using ha

lemma range_cover (N k : ℕ) : Green37.IsAPCover ((range (k*N+1) : Finset ℕ) : Set ℕ) N k := by
  intro d hd
  refine (contains_iff _ hd.1).mpr ⟨0, ?_⟩
  intro i hi
  rw [zero_add, mem_range]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.le_of_lt hi) hd.2)

lemma div_flag (v : ℕ) : 1 / (1+v) = if v = 0 then 1 else 0 := by
  split
  · simp_all
  · exact Nat.div_eq_of_lt (by omega)
end OMA

theorem OMA.solution : Green37.green_37.answer = OMA.answer → type_of% @Green37.green_37 := by
  intro h
  rw [h]
  intro N k
  cases k with
  | zero =>
    rw [show OMA.answer N 0 = 0 by simp [OMA.answer]]
    refine ⟨⟨∅, rfl, ?_⟩, fun y _ => Nat.zero_le y⟩
    intro d hd
    exact (OMA.contains_iff ∅ hd.1).mpr ⟨0, by simp⟩
  | succ k =>
    classical
    let P : ℕ → Prop := fun m =>
      ∃ A : Finset ℕ, A.card = m ∧ Green37.IsAPCover (A : Set ℕ) N (k+1)
    let U := (k+1)*N+1
    have hU : P U := ⟨Finset.range U, Finset.card_range U, OMA.range_cover N (k+1)⟩
    have hP : ∃ m, P m := ⟨U, hU⟩
    let m := Nat.find hP
    have hm : P m := Nat.find_spec hP
    have hmin (y : ℕ) (hy : P y) : m ≤ y := Nat.find_min' hP hy
    have hmU := hmin U hU
    change IsLeast {a | P a} (OMA.answer N (k+1))
    suffices he : OMA.answer N (k+1) = m by
      rw [he]
      exact ⟨hm, fun y hy => hmin y hy⟩
    let W (b : ℕ) := OMA.ways (k*N) k (OMA.window N (k+1)) 0 ∅ (OMA.dirs N) b
    have ha : OMA.answer N (k+1) = ∑ b ∈ Finset.range U, 1 / (1 + W b) := by
      simp [OMA.answer, U, W]
    rw [ha]
    calc
      _ = ∑ b ∈ Finset.range U, if b < m then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro b hb
        have hbU : b ≤ U := (Finset.mem_range.mp hb).le
        have hp : 0 < W b ↔ m ≤ b := by
          rw [show 0 < W b ↔ _ from OMA.ways_initial N k b hbU]
          constructor
          · rintro ⟨A, hc, hA⟩
            exact (hmin A.card ⟨A, rfl, hA⟩).trans hc
          · intro hmb
            obtain ⟨A, hAc, hA⟩ := hm
            exact ⟨A, hAc ▸ hmb, hA⟩
        have hz : W b = 0 ↔ b < m := by omega
        rw [OMA.div_flag]
        by_cases hbm : b < m
        · rw [if_pos (hz.mpr hbm), if_pos hbm]
        · rw [if_neg (fun hw => hbm (hz.mp hw)), if_neg hbm]
      _ = m := by
        rw [← Finset.sum_filter]
        have hR : (Finset.range U).filter (· < m) = Finset.range m := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hR]
        simp