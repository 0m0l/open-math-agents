import OMAReductions.R_oeis_a261725_R2

-- Credit: @a458312

/-!
## A261725. Excursions in decimal boxes

See OEIS A261725 (Eric Angelini) and Left to Solve. The definitions are
from the project statement, credited there to Sudharsan Rajendiran.
The ideas of leading drops and fresh scans also appear in desk note
466805, R1, and mariebks's notes. Here the number of exceptional
dimensions is controlled by a count of still unused vertices.
-/

namespace Decimal
open OMA.S_oeis_a261725 Finset Filter
noncomputable section
open scoped Classical

/-- Membership before time n. -/
def Seen (n x : ℕ) := ∃ i < n, a i = x

lemma seen_succ (n x : ℕ) : Seen (n+1) x ↔ Seen n x ∨ a n = x := by
  constructor
  · rintro ⟨i,hi,e⟩
    rcases (by omega : i < n ∨ i = n) with h|rfl
    · exact Or.inl ⟨i,h,e⟩
    exact Or.inr e
  rintro (⟨i,hi,e⟩|e)
  · exact ⟨i,by omega,e⟩
  exact ⟨n,by omega,e⟩

lemma spec (n : ℕ) : ¬ Seen (n+1) (a (n+1)) ∧ Adj (a n) (a (n+1)) ∧
    ∀ x, ¬ Seen (n+1) x → Adj (a n) x → a (n+1) ≤ x :=
  OMA.R_oeis_a261725_R2.spec n

theorem one_to_one : Function.Injective a := OMA.R_oeis_a261725_R2.one_to_one

lemma unbounded (b : ℕ) : ∃ n, b ≤ a n := by
  by_contra! h
  have hh : (range (b+1)).image a ⊆ range b := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (h i)
  have hc := card_le_card hh
  rw [card_image_of_injective _ one_to_one, card_range, card_range] at hc
  omega

lemma first_large (b : ℕ) (hb : 0 < b) :
    ∃ n, b ≤ a (n+1) ∧ ∀ i ≤ n, a i < b := by
  let n := Nat.find (unbounded b)
  have hn : b ≤ a n := Nat.find_spec (unbounded b)
  have h0 : a 0 = 0 := rfl
  have h : n ≠ 0 := by intro e; rw [e] at hn; omega
  refine ⟨n-1,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)],?_⟩
  intro i hi
  exact lt_of_not_ge (Nat.find_min (unbounded b) (show i < n by omega))

lemma same_digit {j k : ℕ} (hj : j < k) (x : ℕ) :
    (10^k+x) / 10^j % 10 = x / 10^j % 10 := by
  obtain ⟨r, hr⟩ := pow_dvd_pow (10:ℕ) (show j+1 ≤ k by omega)
  rw [hr,pow_succ,mul_assoc,add_comm, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

lemma translate {k x y : ℕ} (hx : x < 10^k) (hy : y < 10^k) :
    Adj (10^k+x) (10^k+y) ↔ Adj x y := by
  constructor
  · rintro ⟨j,h⟩
    have hj : j < k := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < 10) hle
      rcases h with h|h <;> omega
    rw [same_digit hj,same_digit hj] at h
    exact ⟨j,by omega⟩
  rintro ⟨j,h⟩
  have hj : j < k := by
    by_contra! hle
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hle
    rcases h with h|h <;> omega
  refine ⟨j,?_⟩
  rw [same_digit hj,same_digit hj]
  omega

lemma digit_bound {k j x : ℕ} (hx : x < 10^k) (hj : j < k) :
    x + 10^j < 10^k ∨ x / 10^j % 10 = 9 := by
  obtain ⟨r,hr⟩ := pow_dvd_pow (10:ℕ) (show j+1 ≤ k by omega)
  rw [hr,pow_succ,mul_assoc] at hx ⊢
  have hb : 0 < (10:ℕ)^j := by positivity
  have hdiv := (Nat.div_lt_iff_lt_mul hb).mpr (show x < (10*r)*10^j by rwa [mul_comm])
  by_cases h : x/10^j+1 < 10*r
  · left
    rw [mul_comm,← Nat.div_lt_iff_lt_mul hb, Nat.add_div_right _ hb]
    exact h
  right
  omega

lemma cross_up {k x y : ℕ} (hx : x < 10^k) (hy : 10^k ≤ y) (ha : Adj x y) :
    ∃ j ≥ k, y = x + 10^j := by
  rcases ha with ⟨j,⟨he,hc⟩|⟨he,_⟩⟩
  · refine ⟨j,?_,he⟩
    by_contra! hj
    have := digit_bound hx hj
    omega
  exact (not_le_of_gt (hx.trans_le hy) (he.symm ▸ Nat.le_add_right y (10^j) : y ≤ x)).elim

lemma only_down {k x y : ℕ} (hx : x < 10^k) (hy : y < 10^k)
    (ha : Adj (10^k+x) y) : y = x := by
  have h : Adj y (10^k+x) := by
    obtain ⟨j,h⟩ := ha
    exact ⟨j,h.symm⟩
  obtain ⟨j,hj,e⟩ := cross_up hy (by omega : 10^k ≤ 10^k+x) h
  rcases hj.eq_or_lt with he|hl
  · subst j; omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 10) (show k+1 ≤ j by omega)
  rw [pow_succ] at hp
  omega

lemma zero_digit {k x : ℕ} (hx : x < 10^k) : Adj x (10^k+x) :=
  ⟨k,Or.inl ⟨add_comm .., by rw [Nat.div_eq_of_lt hx]; decide⟩⟩

lemma first_exit {n k : ℕ} (hx : a n < 10^k) (hy : 10^k ≤ a (n+1))
    (hf : ∀ i ≤ n, a i < 10^k) : a (n+1) = 10^k + a n := by
  have nf : ¬ Seen (n+1) (10^k+a n) := by
    rintro ⟨i,hi,e⟩
    have := hf i (by omega)
    omega
  have hu := (spec n).2.2 _ nf (zero_digit hx)
  obtain ⟨j,hj,e⟩ := cross_up hx hy (spec n).2.1
  have := Nat.pow_le_pow_right (by decide : 0 < 10) hj
  omega

lemma dec (x : ℕ) (hx : 0 < x) :
    ∃ y < x, Adj x y ∧ (∀ z, Adj x z → y ≤ z) ∧
      ∀ d : ℕ, 10^d ≤ x → y % 10^d = x % 10^d := by
  let j := Nat.log 10 x
  have hl : 10^j ≤ x := Nat.pow_log_le_self _ hx.ne'
  have hu : x < 10^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hp : 0 < (10:ℕ)^j := by positivity
  refine ⟨x-10^j,by omega,⟨j,Or.inr ⟨(Nat.sub_add_cancel hl).symm,?_⟩⟩,?_,?_⟩
  · have hb : (x-10^j)/10^j < 9 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [pow_succ] at hu
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  intro z hz
  rcases hz with ⟨i,⟨e,_⟩|⟨e,_⟩⟩
  · exact (Nat.sub_le ..).trans (e.symm ▸ Nat.le_add_right x (10^i) : x ≤ z)
  have he : i ≤ j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show j+1 ≤ i by omega)
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 10) he
  omega
  intro d hd
  have dj : d ≤ j := Nat.le_log_of_pow_le (by decide) hd
  nth_rw 2 [← Nat.sub_add_cancel hl]
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 10 dj),Nat.add_zero,Nat.mod_mod]

lemma dec_seen {N x y : ℕ} (h : Seen N x) (hb : y < a N)
    (hy : Adj x y) (hle : ∀ z, Adj x z → y ≤ z) : Seen N y := by
  by_contra neg
  obtain ⟨t,ht,et⟩ := h
  have nf : ¬ Seen (t+1) y := by
    rintro ⟨i,hi,e⟩
    exact neg ⟨i,by omega,e⟩
  subst x
  have e := le_antisymm ((spec t).2.2 y nf hy) (hle _ (spec t).2.1)
  rcases (by omega : t+1 < N ∨ t+1 = N) with h|h
  · exact neg ⟨_,h,e⟩
  rw [h] at e
  omega

/-- Descend in the new layer. The mate of the current vertex in the old
layer is already used, and all smaller offsets in the new layer are fresh. -/
theorem descend {N k B : ℕ} (hb : 0 < B) (hN : 10^k ≤ a N)
    (x : ℕ) (hx : x < 10^k) (hs : Seen N x)
    (n : ℕ) (hn : N ≤ n) (he : a n = 10^k+x)
    (hf : ∀ y, y ≤ x ∨ y < B → ¬ Seen n (10^k+y)) (hupp : ∀ j < n, a j < 2*10^k) :
    ∃ i ≥ N, 10^k ≤ a i ∧ a i < 10^k+B ∧ (∀ y < B, ¬ Seen i (10^k+y)) ∧
    (∀ j < i, a j < 2*10^k) ∧ ∀ d : ℕ, B = 10^d → a i = 10^k+x%B := by
  induction x using Nat.strong_induction_on generalizing n with
  | h x ih =>
    by_cases h : x < B
    · exact ⟨n,hn,by omega,by omega,fun y hy => hf y (.inr hy),hupp,by
        intro d _
        rwa [Nat.mod_eq_of_lt h]⟩
    obtain ⟨y,hlt,hy,hle,hmod⟩ := dec x (by omega)
    have hsy := dec_seen hs (by omega : y < a N) hy hle
    have nn : ¬ Seen (n+1) (10^k+y) := by
      rw [seen_succ]
      exact not_or.mpr ⟨hf y (.inl hlt.le),by omega⟩
    have hu := (spec n).2.2 _ nn (by rw [he];exact (translate hx (by omega)).mpr hy)
    have ha := (spec n).2.1
    rw [he] at ha
    have hl : 10^k ≤ a (n+1) := by
      by_contra! hdown
      have e := only_down hx hdown ha
      obtain ⟨j,hj,ej⟩ := hs
      exact (spec n).1 ⟨j,by omega,ej.trans e.symm⟩
    have hlow : y ≤ a (n+1)-10^k := by
      apply hle
      apply (translate hx (by omega)).mp
      rwa [Nat.add_sub_of_le hl]
    have hr : ∀ z, z ≤ y ∨ z < B → ¬ Seen (n+1) (10^k+z) := by
      intro z hz
      rw [seen_succ]
      exact not_or.mpr ⟨hf z (by omega),by omega⟩
    have hup : ∀ j < n+1, a j < 2*10^k := by
      intro j hj
      rcases (by omega : j < n ∨ j = n) with h'|rfl
      · exact hupp j h'
      omega
    obtain ⟨i,hi,h1,h2,h3,h4,h5⟩ :=
      ih y hlt (by omega) hsy (n+1) (by omega) (by omega) hr hup
    refine ⟨i,hi,h1,h2,h3,h4,?_⟩
    intro d hd
    rw [h5 d hd,hd,hmod d (by omega)]

/-- Index of the first term at least 10^k. -/
def time (k : ℕ) := Nat.find (unbounded (10^k))

lemma time_hit (k : ℕ) : 10^k ≤ a (time k) := Nat.find_spec (unbounded (10^k))

lemma before {k i : ℕ} (ht : i < time k) : a i < 10^k :=
  lt_of_not_ge (Nat.find_min (unbounded (10^k)) ht)

lemma time_mono : Monotone time := by
  intro i j h
  exact Nat.find_min' (unbounded (10^i)) ((Nat.pow_le_pow_right (by decide) h).trans (time_hit j))

/-- The first visit of the small translated box occurs on descent from the
first entrance of the power layer. All earlier turns lie below twice that power. -/
theorem entry (k B : ℕ) (hb : 0 < B) :
    ∃ i ≥ time k, 10^k ≤ a i ∧ a i < 10^k+B ∧
      (∀ y < B, ¬ Seen i (10^k+y)) ∧ (∀ j < i, a j < 2*10^k) ∧
      ∀ d : ℕ, B = 10^d → a i = 10^k + a (time k - 1) % B := by
  obtain ⟨n,hf,hs⟩ := first_large (10^k) (by positivity)
  have he := first_exit (hs n le_rfl) hf hs
  have ht : time k = n+1 := by
    have hu : time k ≤ n+1 := Nat.find_min' (unbounded (10^k)) hf
    by_contra hn
    exact (hs (time k) (by omega)).not_ge (time_hit k)
  rw [ht,Nat.add_sub_cancel]
  refine descend hb hf (a n) (hs n le_rfl) ⟨n,by omega,rfl⟩ (n+1) le_rfl he ?_ ?_
  · rintro y _ ⟨j,hj,e⟩
    have := hs j (by omega)
    omega
  intro j hj
  have := hs j (by omega)
  omega

/-- A finite greedy scan. The starting vertex is unrestricted. A scan
ends at a vertex with no unused neighbor in this box. -/
structure Scan (B : ℕ) (u : ℕ → ℕ) (L : ℕ) : Prop where
  inside : ∀ i ≤ L, u i < B
  unique : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j
  edge : ∀ i < L, Adj (u i) (u (i+1))
  rule : ∀ i ≤ L, ∀ y < B, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
    i < L ∧ u (i+1) ≤ y

def Clean (B k : ℕ) := ∀ n, time k ≤ n → n < time (k+1) → B ≤ a n

def Inside (H B x : ℕ) := H ≤ x ∧ x < H+B

lemma until_exit (H B n : ℕ) (hin : Inside H B (a n)) :
    ∃ L, (∀ i ≤ L, Inside H B (a (n+i))) ∧ ¬ Inside H B (a (n+(L+1))) := by
  obtain ⟨j,hj⟩ := first_large (H+B+1+(range (n+1)).sup a) (by omega)
  have ex : ∃ t, ¬ Inside H B (a (n+t)) := by
    have hu : n ≤ j+1 := by
      by_contra! h
      have hh := le_sup (f:=a) (mem_range.mpr (by omega : j+1 < n+1))
      omega
    refine ⟨j+1-n,?_⟩
    rw [Nat.add_sub_of_le hu]
    unfold Inside
    omega
  let t := Nat.find ex
  have hn : ¬ Inside H B (a (n+t)) := Nat.find_spec ex
  have hp : t ≠ 0 := by intro e; rw [e,Nat.add_zero] at hn; exact hn hin
  refine ⟨t-1,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]⟩
  intro i hi
  exact not_not.mp (Nat.find_min ex (show i < t by omega))

lemma regular_exit {k B n L : ℕ} (hB : B ≤ 10^k) (hc : Clean B k)
    (ht : time k ≤ n) (hu : ∀ j < n, a j < 2*10^k)
    (hi : ∀ i ≤ L, Inside (10^k) B (a (n+i)))
    (hout : ¬ Inside (10^k) B (a (n+(L+1)))) :
    10^k+B ≤ a (n+(L+1)) := by
  have ht' : n+L < time (k+1) := by
    by_contra! h
    have hhit := time_hit (k+1)
    rw [pow_succ] at hhit
    by_cases h' : time (k+1) < n
    · have := hu _ h'; omega
    have h0 := (hi (time (k+1)-n) (by omega)).2
    rw [Nat.add_sub_of_le (by omega : n ≤ time (k+1))] at h0
    omega
  by_contra! hsmall
  have hdown : a (n+(L+1)) < 10^k := by unfold Inside at hout; omega
  obtain ⟨h0,h1⟩ := hi L le_rfl
  have hstep := (spec (n+L)).2.1
  rw [Nat.add_assoc n L 1,← Nat.add_sub_of_le h0] at hstep
  have hm := only_down (k:=k) (x:=a (n+L)-10^k) (by omega) hdown hstep
  have hlast : n+(L+1) < time (k+1) := by
    by_contra! h
    have he : n+(L+1) = time (k+1) := by omega
    rw [he] at hdown
    have hh := time_hit (k+1)
    rw [pow_succ] at hh
    omega
  have := hc (n+(L+1)) (by omega) hlast
  omega

/-- If the first departure from a fresh box is upwards, its projection
is a complete greedy scan whatever its first offset was. -/
theorem project {k B n L : ℕ} (hB : B ≤ 10^k)
    (fresh : ∀ y < B, ¬ Seen n (10^k+y))
    (hi : ∀ i ≤ L, Inside (10^k) B (a (n+i)))
    (hout : 10^k+B ≤ a (n+(L+1))) :
    Scan B (fun i => a (n+i)-10^k) L := by
  let u := fun i => a (n+i)-10^k
  have he (i : ℕ) (h : i ≤ L) : a (n+i) = 10^k+u i :=
    (Nat.add_sub_of_le (hi i h).1).symm
  have hb (i : ℕ) (h : i ≤ L) : u i < B := by
    have := (hi i h).2
    have := he i h
    omega
  refine ⟨hb,?_,?_,?_⟩
  · intro i hl j hr e
    have hh : a (n+i) = a (n+j) := by rw [he i hl,he j hr,show u i = u j from e]
    exact Nat.add_left_cancel (one_to_one hh)
  · intro i hi'
    have h := (spec (n+i)).2.1
    rw [Nat.add_assoc n i 1,he i hi'.le,he (i+1) hi'] at h
    exact (translate ((hb i hi'.le).trans_le hB) ((hb (i+1) hi').trans_le hB)).mp h
  intro i hi' y hy ha unused
  have nf : ¬ Seen (n+i+1) (10^k+y) := by
    rintro ⟨j,hj,e⟩
    by_cases h : j < n
    · exact fresh y hy ⟨j,h,e⟩
    have ee := he (j-n) (by omega)
    rw [Nat.add_sub_of_le (show n ≤ j by omega)] at ee
    exact unused (j-n) (by omega) (Nat.add_left_cancel (ee.symm.trans e))
  have hh : Adj (a (n+i)) (10^k+y) := by
    rw [he i hi']
    exact (translate ((hb i hi').trans_le hB) (hy.trans_le hB)).mpr ha
  have hu := (spec (n+i)).2.2 _ nf hh
  rw [Nat.add_assoc n i 1] at hu
  have lt : i < L := by
    by_contra! h
    rw [show i = L by omega] at hu
    omega
  rw [he (i+1) lt] at hu
  exact ⟨lt,Nat.le_of_add_le_add_left hu⟩

theorem fresh_scan {k B : ℕ} (hb : 0 < B) (hB : B ≤ 10^k) (hc : Clean B k) :
    ∃ n L, time k ≤ n ∧ n+L < time (k+1) ∧
      Scan B (fun i => a (n+i)-10^k) L ∧ (∀ j ≤ L, 10^k ≤ a (n+j)) ∧
      ∀ d : ℕ, B = 10^d → a n = 10^k + a (time k - 1) % B := by
  obtain ⟨n,ht,hl,hr,fresh,hu,initial⟩ := entry k B hb
  obtain ⟨L,hi,hout⟩ := until_exit (10^k) B n ⟨hl,hr⟩
  have go := regular_exit hB hc ht hu hi hout
  refine ⟨n,L,ht,?_,project hB fresh hi go,fun j hj => (hi j hj).1,initial⟩
  by_contra! h
  have hhit := time_hit (k+1)
  rw [pow_succ] at hhit
  by_cases h' : time (k+1) < n
  · have := hu _ h'; omega
  have he := (hi (time (k+1)-n) (by omega)).2
  rw [Nat.add_sub_of_le (by omega : n ≤ time (k+1))] at he
  omega

/-- Exceptional power layers spend distinct places still free when
the walk first left the low box. -/
theorem finite_budget (d : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, d ≤ k ∧ ¬ Clean (10^d) k) :
    time d + s.card ≤ 10^d := by
  have hex : ∀ k, ∃ i, k ∈ s →
      time k ≤ i ∧ i < time (k+1) ∧ a i < 10^d := by
    intro k
    by_cases h : k ∈ s
    · have h' := (hs k h).2
      unfold Clean at h'
      push Not at h'
      obtain ⟨i,h1,h2,h3⟩ := h'
      exact ⟨i,fun _ => ⟨h1,h2,h3⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose i hi using hex
  have strict : ∀ j ∈ s, ∀ k ∈ s, j < k → i j < i k := by
    intro j hj k hk hjk
    exact (hi j hj).2.1.trans_le ((time_mono hjk).trans (hi k hk).1)
  have he : Set.InjOn i (↑s : Set ℕ) := by
    intro j hj k hk h
    rcases lt_trichotomy j k with lt|rfl|gt
    · exact ((strict j hj k hk lt).ne h).elim
    · rfl
    exact ((strict k hk j hj gt).ne h.symm).elim
  have hd : Disjoint (range (time d)) (s.image i) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact (mem_range.mp hx).not_ge ((time_mono (hs k hk).1).trans (hi k hk).1)
  have sub : ((range (time d)) ∪ s.image i).image a ⊆ range (10^d) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply mem_range.mpr
    rcases mem_union.mp hx with h|h
    · exact before (mem_range.mp h)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact (hi k hk).2.2
  have h := card_le_card sub
  rw [card_image_of_injective _ one_to_one,card_union_of_disjoint hd,card_range,
    card_image_of_injOn he,card_range] at h
  exact h

theorem finite_bad (d : ℕ) : {k | d ≤ k ∧ ¬ Clean (10^d) k}.Finite := by
  by_contra h
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq h (10^d+1)
  have := finite_budget d s (fun k hk => hs hk)
  omega

lemma positive_time (k : ℕ) : 0 < time k := by
  by_contra! h
  have hh := time_hit k
  rw [show time k = 0 by omega, show a 0 = 0 from rfl] at hh
  have hpos : 0 < (10:ℕ)^k := by positivity
  omega

/-- The scan started at zero is the prefix up to the first exit. -/
theorem first_scan (k : ℕ) : Scan (10^k) a (time k-1) := by
  have hp := positive_time k
  refine ⟨?_,fun _ _ _ _ e => one_to_one e,fun i _ => (spec i).2.1,?_⟩
  · intro j hj
    exact before (by omega)
  intro i hi y hy ha fresh
  have nf : ¬ Seen (i+1) y := by
    rintro ⟨j,hj,e⟩
    exact fresh j (by omega) e
  have hh := (spec i).2.2 _ nf ha
  have lt : i+1 < time k := by
    by_contra! h
    rw [show i+1 = time k by omega] at hh
    have := time_hit k
    omega
  exact ⟨by omega,hh⟩

/-- With the exception of a single finite set of dimensions of size at
most the number of unvisited cells of the initial box, the terminal
offset dictates an entire scan in the new layer. -/
theorem replica (d : ℕ) :
    ∃ (E : Finset ℕ) (f : ℕ → ℕ) (L : ℕ), Scan (10^d) f L ∧ f 0 = 0 ∧
      L+1+E.card ≤ 10^d ∧
      ∀ k ≥ d, k ∉ E → ∃ (v : ℕ → ℕ) (P : ℕ) (u : ℕ → ℕ) (T n : ℕ),
      Scan (10^k) v P ∧ v 0 = 0 ∧ Scan (10^d) u T ∧ u 0 = v P % 10^d ∧
      (∀ j ≤ T, a (n+j) = 10^k+u j) ∧ ∀ j ≤ n+T, a j < 10^(k+1) := by
  let E := (finite_bad d).toFinset
  have he (k : ℕ) : k ∈ E ↔ d ≤ k ∧ ¬ Clean (10^d) k := by
    simp [E]
  have hb := finite_budget d E (fun k hk => (he k).mp hk)
  have := positive_time d
  refine ⟨E,a,time d-1,first_scan d,rfl,by omega,?_⟩
  intro k hk hke
  have hc : Clean (10^d) k := by
    by_contra h
    exact hke ((he k).mpr ⟨hk,h⟩)
  obtain ⟨n,T,_,ht,scan,low,initial⟩ :=
    fresh_scan (by positivity) (Nat.pow_le_pow_right (by decide) hk) hc
  refine ⟨a,time k-1,fun j => a (n+j)-10^k,T,n,first_scan k,rfl,scan,?_,?_,?_⟩
  · change a n-10^k = a (time k-1)%10^d
    rw [initial d rfl,Nat.add_sub_cancel_left]
  · intro j hj
    exact (Nat.add_sub_of_le (low j hj)).symm
  intro j hj
  exact before (hj.trans_lt ht)

end
end Decimal

theorem OMA.solution : OMA.R_oeis_a261725_R2.H1 := by
  intro d
  obtain ⟨E,f,L,h,z,b,rest⟩ := Decimal.replica d
  refine ⟨E,f,L,⟨h.inside,h.unique,h.edge,h.rule⟩,z,b,?_⟩
  intro k hk he
  obtain ⟨v,P,u,T,n,hv,hv0,hu,hu0,h1,h2⟩ := rest k hk he
  exact ⟨v,P,u,T,n,⟨hv.inside,hv.unique,hv.edge,hv.rule⟩,hv0,
    ⟨hu.inside,hu.unique,hu.edge,hu.rule⟩,hu0,h1,h2⟩
