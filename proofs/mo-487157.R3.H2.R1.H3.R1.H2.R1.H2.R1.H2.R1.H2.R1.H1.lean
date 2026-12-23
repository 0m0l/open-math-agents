import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open scoped BigOperators
namespace OMA.RibbonCore

-- Independently checked core lemmas (see replay log). Exact ZMod modulo comparisons checked against Mathlib.Data.ZMod.Basic.
theorem bounded_cast_eq (p a b : ℕ) (ha : a ≤ p) (hb : b ≤ p)
    (h : (a : ZMod p) = (b : ZMod p)) :
    a = b ∨ (a = p ∧ b = 0) ∨ (a = 0 ∧ b = p) := by
  have hmod := (ZMod.natCast_eq_natCast_iff' a b p).mp h
  rcases eq_or_lt_of_le ha with ha' | ha'
  · rcases eq_or_lt_of_le hb with hb' | hb'
    · left; omega
    · right; left
      rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb'] at hmod
      omega
  · rcases eq_or_lt_of_le hb with hb' | hb'
    · right; right
      rw [hb', Nat.mod_self, Nat.mod_eq_of_lt ha'] at hmod
      omega
    · left
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
      exact hmod

-- Odd k: both signed differences vanish; exactly one signed orientation class has all p.
theorem odd_counts (p a b c d : ℕ) (hodd : p % 2 = 1)
    (hs : a + b + c + d = p)
    (h1 : (a : ZMod p) = (b : ZMod p))
    (h2 : (c : ZMod p) = (d : ZMod p)) :
    a = p ∨ b = p ∨ c = p ∨ d = p := by
  have hA := bounded_cast_eq p a b (by omega) (by omega) h1
  have hB := bounded_cast_eq p c d (by omega) (by omega) h2
  rcases hA with hA | hA | hA
  · rcases hB with hB | hB | hB
    · omega
    · omega
    · omega
  · omega
  · omega

-- Even k: unsigned class counts vanish; all orientations share physical assignment.
theorem even_counts (p a b : ℕ) (hs : a + b = p)
    (h : (a : ZMod p) = 0) :
    a = p ∨ b = p := by
  have h0 : (a : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using h
  rcases bounded_cast_eq p a 0 (by omega) (by omega) h0 with h' | h' | h' <;> omega

-- Translation invariance and sign reversal of a leading moment over ANY field.
-- Prove translation directly by sum decomposition using power expansions.
theorem leading_translate {F : Type*} [Field F] {α : Type*}
    (s : Finset α) (f : α → F) (k : ℕ)
    (h : ∀ j < k, ∑ x ∈ s, f x ^ j = 0) (b : F) :
    ∑ x ∈ s, (f x + b)^k = ∑ x ∈ s, f x ^ k := by
  classical
  simp_rw [add_pow]
  rw [Finset.sum_comm]
  rw [show Finset.range (k+1) = insert k (Finset.range k) by
    ext j; simp; omega]
  rw [Finset.sum_insert (by simp)]
  have hz : ∀ j ∈ Finset.range k,
      ∑ x ∈ s, f x ^ j * b^(k-j) * (k.choose j : F) = 0 := by
    intro j hj
    rw [← Finset.sum_mul, ← Finset.sum_mul, h j (Finset.mem_range.mp hj)]
    simp
  rw [Finset.sum_eq_zero hz, add_zero]
  simp

theorem leading_neg {F : Type*} [Field F] {α : Type*}
    (s : Finset α) (f : α → F) (k : ℕ) :
    ∑ x ∈ s, (-f x)^k = (-1 : F)^k * ∑ x ∈ s, f x ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact neg_pow (f x) k

end OMA.RibbonCore

namespace OMA.RibbonCore

-- A path from low to high integer levels must contain a crossing edge.
-- Generic relation, no connectivity/Finset assumptions.
theorem path_cross {α : Type*} (r : α → α → Prop) (q : α → ℤ)
    (step : ∀ a b, r a b → |q b - q a| = 1)
    (m : ℤ) {a b : α} (hr : Relation.ReflTransGen r a b)
    (ha : q a ≤ m) (hb : m < q b) :
    ∃ x y, r x y ∧ q x = m ∧ q y = m+1 := by
  induction hr with
  | refl => omega
  | @tail b c hab hbc ih =>
    by_cases h : m < q b
    · exact ih h
    · have hs := step b c hbc
      have hle : q b ≤ m := by omega
      rw [abs_of_nonneg (by omega)] at hs
      exact ⟨b,c,hbc,by omega,by omega⟩

-- Adjacent integer levels in a connected injectively projected tile must be neighbors.
-- R already includes membership, so no need to separately prove membership of path nodes.
theorem consecutive_adjacent {α : Type*} (s : Set α) (r : α → α → Prop)
    (q : α → ℤ) (step : ∀ a b, r a b → |q b-q a|=1)
    (mem : ∀ a b, r a b → a ∈ s ∧ b ∈ s)
    (inj : Set.InjOn q s)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hc : Relation.ReflTransGen r a b) (hq : q b = q a+1) : r a b := by
  obtain ⟨x,y,hxy,hx,hy⟩ := path_cross r q step (q a) hc (by omega) (by omega)
  have hm := mem x y hxy
  have heq1 : x = a := inj hm.1 ha hx
  have heq2 : y = b := inj hm.2 hb (by omega)
  subst x
  subst y
  exact hxy

-- Surjectivity onto intervening levels follows from any connected tile.
theorem intervening_level {α : Type*} (s : Set α) (r : α → α → Prop)
    (q : α → ℤ) (step : ∀ a b, r a b → |q b-q a|=1)
    (mem : ∀ a b, r a b → a ∈ s ∧ b ∈ s)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hc : Relation.ReflTransGen r a b) (m : ℤ)
    (hlo : q a ≤ m) (hhi : m ≤ q b) : ∃ x ∈ s, q x = m := by
  by_cases h : m = q b
  · exact ⟨b,hb,h.symm⟩
  · obtain ⟨x,y,hxy,hx,hy⟩ := path_cross r q step m hc hlo (by omega)
    exact ⟨x,(mem x y hxy).1,hx⟩

end OMA.RibbonCore

namespace OMA.RibbonCore
theorem monotone_along_levels {α : Type*} (s : Set α) (r : α → α → Prop)
    (q f : α → ℤ) (step : ∀ a b, r a b → |q b-q a|=1)
    (mem : ∀ a b, r a b → a ∈ s ∧ b ∈ s)
    (inj : Set.InjOn q s)
    (conn : ∀ a ∈ s, ∀ b ∈ s, Relation.ReflTransGen r a b)
    (mono : ∀ a b, r a b → q b=q a+1 → f a≤f b)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (h : q a ≤ q b) :
    f a ≤ f b := by
  have aux : ∀ n : ℕ, ∀ u ∈ s, ∀ v ∈ s, q v-q u=(n:ℤ) → f u≤f v := by
    intro n
    induction n with
    | zero =>
      intro u hu v hv huv
      have heq : u = v := inj hu hv (by omega)
      simpa [heq]
    | succ n ih =>
      intro u hu v hv huv
      obtain ⟨x,hx,hqx⟩ := intervening_level s r q step mem hu hv
        (conn u hu v hv) (q u+1) (by omega) (by omega)
      have hux := consecutive_adjacent s r q step mem inj hu hx
        (conn u hu x hx) hqx
      exact le_trans (mono u x hux hqx) (ih x hx v hv (by omega))
  apply aux (q b-q a).toNat a ha b hb
  omega

end OMA.RibbonCore


namespace OMA.RibbonCore

theorem residue_count_const {p : ℕ} [Fact p.Prime] {α : Type*}
    (s : Finset α) (f : α → ZMod p) (hs : s.card = p)
    (h : ∀ j < p-1, ∑ x ∈ s, f x ^ j = 0) (r : ZMod p) :
    ((s.filter fun x => f x = r).card : ZMod p) =
      -(∑ x ∈ s, f x ^ (p-1)) := by
  classical
  have hp : 0 < p-1 := by have := Fact.out (p := p.Prime); have := this.two_le; omega
  have ht := leading_translate s f (p-1) h (-r)
  have hpow (x : α) : (f x + -r)^(p-1) = if f x ≠ r then 1 else 0 := by
    by_cases hx : f x = r
    · simp [hx, Nat.ne_of_gt hp]
    · have hn : f x + -r ≠ 0 := by
        intro he
        apply hx
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using he)
      simp [hx, ZMod.pow_card_sub_one_eq_one hn]
  simp_rw [hpow] at ht
  rw [Finset.sum_boole] at ht
  have hcard := Finset.card_filter_add_card_filter_not (s := s) (p := fun x => f x = r)
  have hcast : (((s.filter fun x => f x = r).card : ℕ) : ZMod p) +
      (((s.filter fun x => f x ≠ r).card : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, hcard, hs, ZMod.natCast_self]
  rw [ht] at hcast
  exact eq_neg_of_add_eq_zero_left hcast

end OMA.RibbonCore
namespace OMA.RibbonCore

theorem uniform_of_moments {p : ℕ} [Fact p.Prime] {α : Type*}
    (s : Finset α) (f : α → ZMod p) (hs : s.card = p)
    (h : ∀ j < p-1, ∑ x ∈ s, f x ^ j = 0)
    (hne : ∃ a ∈ s, ∃ b ∈ s, f a ≠ f b) (r : ZMod p) :
    (s.filter fun x => f x = r).card = 1 := by
  classical
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have hlt (a : ZMod p) : (s.filter fun x => f x = a).card < p := by
    have hle := Finset.card_filter_le s (fun x => f x = a)
    by_contra hn
    have heq : (s.filter fun x => f x = a).card = s.card := by omega
    have hall := Finset.card_filter_eq_iff.mp heq
    obtain ⟨u,hu,v,hv,hn'⟩ := hne
    exact hn' ((hall u hu).trans (hall v hv).symm)
  have hequal (a : ZMod p) : (s.filter fun x => f x = a).card =
      (s.filter fun x => f x = r).card := by
    have he := (residue_count_const s f hs h a).trans (residue_count_const s f hs h r).symm
    rcases bounded_cast_eq p _ _ (le_of_lt (hlt a)) (le_of_lt (hlt r)) he with h' | h' | h'
    · exact h'
    · have := hlt a; omega
    · have := hlt r; omega
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := s) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [hs] at hsum
  simp_rw [hequal] at hsum
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  exact Nat.eq_of_mul_eq_mul_left hp (by simpa using hsum.symm)

end OMA.RibbonCore
namespace OMA.RibbonCore
open OMA.S_mo_487157

def sideRel (s : Finset Cell) (a b : Cell) : Prop :=
  a ∈ s ∧ b ∈ s ∧ |a.1-b.1| + |a.2-b.2| = 1

def diagSum (z : Cell) : ℤ := z.1 + z.2

theorem side_diag_step (s : Finset Cell) (a b : Cell) (h : sideRel s a b) :
    |diagSum b-diagSum a| = 1 := by
  have he := h.2.2
  unfold diagSum
  by_cases hx : a.1-b.1 ≤ 0 <;> by_cases hy : a.2-b.2 ≤ 0
  all_goals
    first
    | rw [abs_of_nonpos hx, abs_of_nonpos hy] at he
    | rw [abs_of_nonpos hx, abs_of_nonneg (by omega : 0 ≤ a.2 - b.2)] at he
    | rw [abs_of_nonneg (by omega : 0 ≤ a.1 - b.1), abs_of_nonpos hy] at he
    | rw [abs_of_nonneg (by omega : 0 ≤ a.1 - b.1), abs_of_nonneg (by omega : 0 ≤ a.2 - b.2)] at he
  all_goals
    by_cases hh : b.1+b.2-(a.1+a.2) ≤ 0
    · rw [abs_of_nonpos hh]; omega
    · rw [abs_of_nonneg (by omega)]; omega

theorem side_diag_mono (s : Finset Cell) (a b : Cell) (h : sideRel s a b)
    (hq : diagSum b=diagSum a+1) : a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  have he := h.2.2
  unfold diagSum at hq
  by_cases hx : a.1-b.1 ≤ 0 <;> by_cases hy : a.2-b.2 ≤ 0
  all_goals
    first
    | rw [abs_of_nonpos hx, abs_of_nonpos hy] at he
    | rw [abs_of_nonpos hx, abs_of_nonneg (by omega : 0 ≤ a.2 - b.2)] at he
    | rw [abs_of_nonneg (by omega : 0 ≤ a.1 - b.1), abs_of_nonpos hy] at he
    | rw [abs_of_nonneg (by omega : 0 ≤ a.1 - b.1), abs_of_nonneg (by omega : 0 ≤ a.2 - b.2)] at he
  all_goals omega

theorem diagonal_monotone (s : Finset Cell) (hc : SideConnected s)
    (hinj : (s.image diagSum).card=s.card) {a b : Cell} (ha : a ∈ s) (hb : b ∈ s)
    (h : diagSum a≤diagSum b) : a.1≤b.1 ∧ a.2≤b.2 := by
  classical
  have inj : Set.InjOn diagSum (s : Set Cell) := Finset.card_image_iff.mp hinj
  have conn : ∀ a ∈ (s : Set Cell), ∀ b ∈ (s : Set Cell),
      Relation.ReflTransGen (sideRel s) a b := hc.2
  exact ⟨monotone_along_levels s (sideRel s) diagSum Prod.fst (side_diag_step s)
      (fun a b h => h.1 |> fun ha => ⟨ha,h.2.1⟩) inj conn
      (fun a b hq hstep => (side_diag_mono s a b hq hstep).1) ha hb h,
    monotone_along_levels s (sideRel s) diagSum Prod.snd (side_diag_step s)
      (fun a b h => ⟨h.1,h.2.1⟩) inj conn
      (fun a b hq hstep => (side_diag_mono s a b hq hstep).2) ha hb h⟩

theorem top_left_corner_L (s : Finset Cell) (p : ℕ) (hc : SideConnected s)
    (hinj : (s.image diagSum).card=s.card)
    (hboard : ∀ z ∈ s, 0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hcorner : (0,(p:ℤ)-1)∈s) :
    ∀ z∈s, z.1=0 ∨ z.2=(p:ℤ)-1 := by
  intro z hz
  have hbound := hboard z hz
  by_cases h : diagSum z≤diagSum (0,(p:ℤ)-1)
  · have hm := diagonal_monotone s hc hinj hz hcorner h
    left; omega
  · have hm := diagonal_monotone s hc hinj hcorner hz (by omega)
    right; omega

theorem bottom_right_corner_L (s : Finset Cell) (p : ℕ) (hc : SideConnected s)
    (hinj : (s.image diagSum).card=s.card)
    (hboard : ∀ z ∈ s, 0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hcorner : ((p:ℤ)-1,0)∈s) :
    ∀ z∈s, z.2=0 ∨ z.1=(p:ℤ)-1 := by
  intro z hz
  have hbound := hboard z hz
  by_cases h : diagSum z≤diagSum ((p:ℤ)-1,0)
  · have hm := diagonal_monotone s hc hinj hz hcorner h
    left; omega
  · have hm := diagonal_monotone s hc hinj hcorner hz (by omega)
    right; omega

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157
theorem diagonal_image_interval (s : Finset Cell) (hc : SideConnected s)
    (hinj : (s.image diagSum).card = s.card) :
    ∃ m : ℤ, s.image diagSum = Finset.Icc m (m+(s.card:ℤ)-1) := by
  classical
  let T := s.image diagSum
  have hn : T.Nonempty := hc.1.image _
  let m := T.min' hn
  let M := T.max' hn
  have hm : m ∈ T := Finset.min'_mem T hn
  have hM : M ∈ T := Finset.max'_mem T hn
  obtain ⟨a,ha,hma⟩ := Finset.mem_image.mp hm
  obtain ⟨b,hb,hMb⟩ := Finset.mem_image.mp hM
  have heq : T = Finset.Icc m M := by
    ext z
    simp only [Finset.mem_Icc]
    constructor
    · intro hz
      exact ⟨Finset.min'_le T z hz, Finset.le_max' T z hz⟩
    · rintro ⟨hlo,hhi⟩
      obtain ⟨w,hw,hq⟩ := intervening_level (s : Set Cell) (sideRel s) diagSum
        (side_diag_step s) (fun _ _ h => ⟨h.1,h.2.1⟩)
        ha hb (hc.2 a ha b hb) z (by omega) (by omega)
      exact Finset.mem_image.mpr ⟨w,hw,hq⟩
  have hcard := congrArg Finset.card heq
  change (s.image diagSum).card = (Finset.Icc m M).card at hcard
  rw [hinj, Int.card_Icc] at hcard
  have hle : m ≤ M := Finset.min'_le T M hM
  have hEnd : M = m+(s.card:ℤ)-1 := by omega
  exact ⟨m, by rw [← hEnd]; exact heq⟩

theorem diag_mod_inj (s : Finset Cell) (p : ℕ) (hc : SideConnected s)
    (hcard : s.card=p) (hinj : (s.image diagSum).card=s.card) :
    Set.InjOn (fun z : Cell => (diagSum z : ZMod p)) (s : Set Cell) := by
  classical
  obtain ⟨m,hm⟩ := diagonal_image_interval s hc hinj
  have hi : Set.InjOn diagSum (s : Set Cell) := Finset.card_image_iff.mp hinj
  intro a ha b hb hab
  apply hi ha hb
  have ha' : diagSum a ∈ s.image diagSum := Finset.mem_image_of_mem _ ha
  have hb' : diagSum b ∈ s.image diagSum := Finset.mem_image_of_mem _ hb
  rw [hm, Finset.mem_Icc, hcard] at ha' hb'
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hab
  rcases le_total (diagSum a) (diagSum b) with hl | hl
  · have hh := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0≤diagSum b-diagSum a)
      (by omega : diagSum b-diagSum a<(p:ℤ)) hd
    omega
  · have hd' : (p:ℤ) ∣ diagSum a-diagSum b := by convert Int.dvd_neg.mpr hd using 1 <;> ring
    have hh := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0≤diagSum a-diagSum b)
      (by omega : diagSum a-diagSum b<(p:ℤ)) hd'
    omega

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

theorem no_perpendicular (s : Finset Cell)
    (hp : Set.InjOn diagSum (s : Set Cell))
    (hm : Set.InjOn (fun z : Cell => z.1-z.2) (s : Set Cell))
    {a b c : Cell} (ha : a∈s) (hb : b∈s) (hc : c∈s)
    (hH : b.2=a.2) (hV : c.1=a.1)
    (hx : |b.1-a.1|=1) (hy : |c.2-a.2|=1) : False := by
  have hx' : b.1-a.1=1 ∨ b.1-a.1= -1 := by
    by_cases h : 0≤b.1-a.1
    · rw [abs_of_nonneg h] at hx; omega
    · rw [abs_of_nonpos (by omega)] at hx; omega
  have hy' : c.2-a.2=1 ∨ c.2-a.2= -1 := by
    by_cases h : 0≤c.2-a.2
    · rw [abs_of_nonneg h] at hy; omega
    · rw [abs_of_nonpos (by omega)] at hy; omega
  rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
  · have he := hp hb hc (by unfold diagSum; omega)
    have h := congrArg Prod.fst he
    omega
  · have he := hm hb hc (by change b.1-b.2 = c.1-c.2; omega)
    have h := congrArg Prod.fst he
    omega
  · have he := hm hb hc (by change b.1-b.2 = c.1-c.2; omega)
    have h := congrArg Prod.fst he
    omega
  · have he := hp hb hc (by unfold diagSum; omega)
    have h := congrArg Prod.fst he
    omega

theorem edge_axes (s : Finset Cell) {a b : Cell} (h : sideRel s a b) :
    (b.2=a.2 ∧ |b.1-a.1|=1) ∨ (b.1=a.1 ∧ |b.2-a.2|=1) := by
  have he := h.2.2
  have hx : |a.1-b.1|=|b.1-a.1| := abs_sub_comm _ _
  have hy : |a.2-b.2|=|b.2-a.2| := abs_sub_comm _ _
  rw [hx,hy] at he
  by_cases hz : b.2=a.2
  · left
    rw [hz,sub_self,abs_zero,add_zero] at he
    exact ⟨hz,he⟩
  · right
    have hn : 0 < |b.2-a.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
    have hh : |b.1-a.1|=0 := by
      have hn' := abs_nonneg (b.1-a.1)
      omega
    have hEq : b.1=a.1 := sub_eq_zero.mp (abs_eq_zero.mp hh)
    exact ⟨hEq,by omega⟩

theorem both_diagonals_straight (s : Finset Cell) (hc : SideConnected s)
    (hp : Set.InjOn diagSum (s : Set Cell))
    (hm : Set.InjOn (fun z : Cell => z.1-z.2) (s : Set Cell)) :
    Straight s := by
  classical
  by_cases hH : ∃ a b, sideRel s a b ∧ b.2=a.2 ∧ |b.1-a.1|=1
  · obtain ⟨a,b,hab,hba,hx⟩ := hH
    right
    refine ⟨a.2,?_⟩
    intro z hz
    have hpath : Relation.ReflTransGen (sideRel s) a z := hc.2 a hab.1 z hz
    have aux : z.2=a.2 ∧ ∃ w∈s, w.2=z.2 ∧ |w.1-z.1|=1 := by
      induction hpath with
      | refl => exact ⟨rfl,b,hab.2.1,hba,hx⟩
      | @tail u v hau huv ih =>
        obtain ⟨hy,w,hw,hwu,hxw⟩ := ih huv.1
        rcases edge_axes s huv with ⟨hvu,hxv⟩ | ⟨hvu,hyv⟩
        · exact ⟨hvu.trans hy,u,huv.1,hvu.symm,by rwa [abs_sub_comm]⟩
        · exact False.elim (no_perpendicular s hp hm huv.1 hw huv.2.1 hwu hvu hxw hyv)
    exact aux.1
  · obtain ⟨a,ha⟩ := hc.1
    left
    refine ⟨a.1,?_⟩
    intro z hz
    have hpath : Relation.ReflTransGen (sideRel s) a z := hc.2 a ha z hz
    induction hpath with
    | refl => rfl
    | @tail u v hau huv ih =>
      rcases edge_axes s huv with ⟨hy,hx⟩ | ⟨hx,hy⟩
      · exact False.elim (hH ⟨u,v,huv,hy,hx⟩)
      · exact hx.trans (ih huv.1)

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

def diag (v : Bool) (z : Cell) : ℤ :=
  if v then z.1 + z.2 else z.1 - z.2

def place (shift : Cell) (sx sy : ℤ) (swap : Bool) (z : Cell) : Cell :=
  let coords := if swap then (z.2, z.1) else z
  (shift.1 + sx * coords.1, shift.2 + sy * coords.2)

def diagAxis (sx sy : ℤ) (v : Bool) : Bool :=
  if sx = sy then v else !v

def diagSign (sx sy : ℤ) (swap v : Bool) : ℤ :=
  if swap then (if v then sy else -sy) else sx

theorem place_injective (shift : Cell) (sx sy : ℤ) (swap : Bool)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    Function.Injective (place shift sx sy swap) := by
  intro x₁ x₂ h
  cases swap <;> simp only [place, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
  · have h1 : x₁.1 = x₂.1 := by
      have h' := add_left_cancel h.1; rcases hsx with rfl | rfl <;> linarith
    have h2 : x₁.2 = x₂.2 := by
      have h' := add_left_cancel h.2; rcases hsy with rfl | rfl <;> linarith
    exact Prod.ext h1 h2
  · have h1 : x₁.2 = x₂.2 := by
      have h' := add_left_cancel h.1; rcases hsx with rfl | rfl <;> linarith
    have h2 : x₁.1 = x₂.1 := by
      have h' := add_left_cancel h.2; rcases hsy with rfl | rfl <;> linarith
    exact Prod.ext h2 h1

theorem congruent_image {T₁ T₂ : Finset Cell} (hcong : Congruent T₁ T₂) :
    ∃ (shift : Cell) (sx sy : ℤ) (swap : Bool),
    (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧
    T₂ = T₁.image (place shift sx sy swap) := by
  obtain ⟨shift, sx, sy, swap, hsx, hsy, hmem⟩ := hcong
  refine ⟨shift, sx, sy, swap, hsx, hsy, ?_⟩
  ext y
  simp only [Finset.mem_image, hmem y, place]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem diagAxis_involutive (sx sy : ℤ) : Function.Involutive (diagAxis sx sy) := by
  intro v
  by_cases h : sx = sy <;> cases v <;> simp [diagAxis,h]

theorem diagSign_cases (sx sy : ℤ) (swap v : Bool)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    diagSign sx sy swap v = 1 ∨ diagSign sx sy swap v = -1 := by
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
    cases swap <;> cases v <;> norm_num [diagSign]

theorem diag_place (shift : Cell) (sx sy : ℤ) (swap v : Bool)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (z : Cell) :
    diag v (place shift sx sy swap z) =
      diagSign sx sy swap v * diag (diagAxis sx sy v) z + diag v shift := by
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
    cases swap <;> cases v <;> norm_num [diag,place,diagAxis,diagSign] <;> ring

def dmom (p : ℕ) (s : Finset Cell) (v : Bool) (k : ℕ) : ZMod p :=
  ∑ x ∈ s, (diag v x : ZMod p)^k

-- Equality of all lower moments and signed leading term for one placement.
theorem dmom_place {p : ℕ} [Fact p.Prime] (s : Finset Cell)
    (shift : Cell) (sx sy : ℤ) (swap v : Bool)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (k : ℕ) (hz : ∀ j < k, dmom p s (diagAxis sx sy v) j = 0) :
    dmom p (s.image (place shift sx sy swap)) v k =
      (diagSign sx sy swap v : ZMod p)^k * dmom p s (diagAxis sx sy v) k := by
  unfold dmom
  rw [Finset.sum_image (fun a _ b _ h => place_injective shift sx sy swap hsx hsy h)]
  simp_rw [diag_place shift sx sy swap v hsx hsy, Int.cast_add, Int.cast_mul]
  have hlow : ∀ j < k,
      ∑ x ∈ s, ((diagSign sx sy swap v : ZMod p) *
        (diag (diagAxis sx sy v) x : ZMod p))^j = 0 := by
    intro j hj
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, show (∑ x ∈ s, (diag (diagAxis sx sy v) x : ZMod p)^j)
      = dmom p s (diagAxis sx sy v) j from rfl, hz j hj, mul_zero]
  rw [leading_translate s
      (fun x => (diagSign sx sy swap v : ZMod p) *
        (diag (diagAxis sx sy v) x : ZMod p)) k hlow (diag v shift : ZMod p)]
  simp_rw [mul_pow]
  rw [Finset.mul_sum]

-- Diagonal injectivity is preserved with the same physical axis assignment.
theorem diag_inj_place (s : Finset Cell) (shift : Cell) (sx sy : ℤ) (swap v : Bool)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (hinj : Set.InjOn (diag (diagAxis sx sy v)) (s : Set Cell)) :
    Set.InjOn (diag v) (s.image (place shift sx sy swap) : Set Cell) := by
  intro a ha b hb hab
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  simp_rw [diag_place shift sx sy swap v hsx hsy] at hab
  have heq : diag (diagAxis sx sy v) x = diag (diagAxis sx sy v) y := by
    rcases diagSign_cases sx sy swap v hsx hsy with h | h <;> rw [h] at hab <;> linarith
  exact congrArg _ (hinj hx hy heq)

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

-- Congruence also transports the final Straight conclusion.
theorem straight_image (s : Finset Cell) (shift : Cell) (sx sy : ℤ)
    (swap : Bool) (hs : Straight s) :
    Straight (s.image (place shift sx sy swap)) := by
  rcases hs with ⟨c,hc⟩ | ⟨c,hc⟩
  · cases swap
    · left
      refine ⟨shift.1 + sx*c, ?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      simp [place,hc x hx]
    · right
      refine ⟨shift.2 + sy*c, ?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      simp [place,hc x hx]
  · cases swap
    · right
      refine ⟨shift.2 + sy*c, ?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      simp [place,hc x hx]
    · left
      refine ⟨shift.1 + sx*c, ?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      simp [place,hc x hx]

theorem straight_congruent {s t : Finset Cell} (hs : Straight s)
    (h : Congruent s t) : Straight t := by
  obtain ⟨a,sx,sy,b,_,_,rfl⟩ := congruent_image h
  exact straight_image s a sx sy b hs

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

theorem uniform_projection_moments {p : ℕ} [Fact p.Prime] (s : Finset Cell)
    (v : Bool) (hcard : s.card = p)
    (hinj : Set.InjOn (fun z : Cell => (diag v z : ZMod p)) (s : Set Cell))
    (k : ℕ) (hk : k < p-1) :
    dmom p s v k = 0 := by
  have hfull : s.image (fun z : Cell => (diag v z : ZMod p)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_iff.mpr hinj, hcard, ZMod.card]
  unfold dmom
  calc
    (∑ x ∈ s, (diag v x : ZMod p)^k) =
      ∑ x ∈ s.image (fun z : Cell => (diag v z : ZMod p)), x^k := by
        symm
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    _ = 0 := by
      rw [hfull]
      apply FiniteField.sum_pow_lt_card_sub_one
      simpa [ZMod.card] using hk

end OMA.RibbonCore


namespace OMA.RibbonCore
open OMA.S_mo_487157

theorem side_diag_step_both (s : Finset Cell) (v : Bool) (a b : Cell)
    (h : sideRel s a b) : |diag v b - diag v a| = 1 := by
  have he := h.2.2
  by_cases hx : a.1-b.1 ≤ 0 <;> by_cases hy : a.2-b.2 ≤ 0
  all_goals
    first
    | rw [abs_of_nonpos hx, abs_of_nonpos hy] at he
    | rw [abs_of_nonpos hx, abs_of_nonneg (by omega : 0 ≤ a.2-b.2)] at he
    | rw [abs_of_nonneg (by omega : 0 ≤ a.1-b.1), abs_of_nonpos hy] at he
    | rw [abs_of_nonneg (by omega : 0 ≤ a.1-b.1), abs_of_nonneg (by omega : 0 ≤ a.2-b.2)] at he
  all_goals
    by_cases hz : diag v b - diag v a ≤ 0
    · rw [abs_of_nonpos hz]; cases v <;> simp [diag] at * <;> omega
    · rw [abs_of_nonneg (by omega)]; cases v <;> simp [diag] at * <;> omega

theorem diag_nonconstant {p : ℕ} [Fact p.Prime] (s : Finset Cell)
    (v : Bool) (hc : SideConnected s) (hcard : s.card = p) :
    ∃ a ∈ s, ∃ b ∈ s, (diag v a : ZMod p) ≠ (diag v b : ZMod p) := by
  have hp := (Fact.out (p := p.Prime)).two_le
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1<s.card)
  have hp' : Relation.ReflTransGen (sideRel s) a b := hc.2 a ha b hb
  have he : ∃ x y, sideRel s x y := by
    cases hp' with
    | refl => exact False.elim (hab rfl)
    | tail h₁ h₂ => exact ⟨_,_,h₂⟩
  obtain ⟨x,y,hxy⟩ := he
  refine ⟨x,hxy.1,y,hxy.2.1,?_⟩
  intro hcast
  have hstep := side_diag_step_both s v x y hxy
  have hz : diag v y - diag v x = 1 ∨ diag v y - diag v x = -1 := by
    by_cases hn : 0 ≤ diag v y - diag v x
    · rw [abs_of_nonneg hn] at hstep; exact Or.inl hstep
    · rw [abs_of_nonpos (by omega)] at hstep; right; omega
  have hzero : ((diag v y - diag v x : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, hcast, sub_self]
  rcases hz with hz | hz <;> rw [hz] at hzero <;> norm_num at hzero

-- Either all p residues are distinct or a least nonzero moment exists before p−1.
theorem exists_nonzero_dmom_of_not_injective {p : ℕ} [Fact p.Prime]
    (s : Finset Cell) (v : Bool) (hc : SideConnected s) (hcard : s.card = p)
    (hni : ¬ Set.InjOn (fun z : Cell => (diag v z : ZMod p)) (s : Set Cell)) :
    ∃ k < p-1, dmom p s v k ≠ 0 := by
  classical
  by_contra! hn
  apply hni
  intro a ha b hb hab
  have hf := uniform_of_moments s (fun z : Cell => (diag v z : ZMod p)) hcard hn
    (diag_nonconstant s v hc hcard) (diag v a : ZMod p)
  have ha' : a ∈ s.filter (fun x => (diag v x : ZMod p) = (diag v a : ZMod p)) :=
    Finset.mem_filter.mpr ⟨ha,rfl⟩
  have hb' : b ∈ s.filter (fun x => (diag v x : ZMod p) = (diag v a : ZMod p)) :=
    Finset.mem_filter.mpr ⟨hb,hab.symm⟩
  exact Finset.card_le_one.mp (by omega : _ ≤ 1) a ha' b hb'

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

-- Untested suffix. Use actual Cell = ℤ × ℤ; a pair (y,x) of residues maps to integer (x,y).
def boardEmbed (p : ℕ) [Fact p.Prime] : (ZMod p × ZMod p) ↪ Cell where
  toFun z := ((z.2.val : ℤ), (z.1.val : ℤ))
  inj' := by
    intro a b h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext
    · apply ZMod.val_injective p
      change (a.1.val:ℤ) = (b.1.val:ℤ) at hy
      exact_mod_cast hy
    · apply ZMod.val_injective p
      change (a.2.val:ℤ) = (b.2.val:ℤ) at hx
      exact_mod_cast hx

theorem boardEmbed_mem (p : ℕ) [Fact p.Prime] (z : Cell) :
    z ∈ (Finset.univ : Finset (ZMod p × ZMod p)).map (boardEmbed p) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ) := by
  classical
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    have hx := ZMod.val_lt a.2
    have hy := ZMod.val_lt a.1
    change 0 ≤ (a.2.val : ℤ) ∧ (a.2.val : ℤ) < (p : ℤ) ∧
      0 ≤ (a.1.val : ℤ) ∧ (a.1.val : ℤ) < (p : ℤ)
    omega
  · rintro ⟨hx0,hxp,hy0,hyp⟩
    refine ⟨((z.2 : ZMod p), (z.1 : ZMod p)), ?_⟩
    apply Prod.ext
    · change ((z.1 : ZMod p).val : ℤ) = z.1
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hx0 hxp]
    · change ((z.2 : ZMod p).val : ℤ) = z.2
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hy0 hyp]

def diagMod (p : ℕ) (v : Bool) (z : Cell) : ZMod p :=
  if v then (z.1 : ZMod p) + (z.2 : ZMod p)
  else (z.1 : ZMod p) - (z.2 : ZMod p)

theorem board_moment (p : ℕ) [Fact p.Prime] (v : Bool) (k : ℕ) :
    ∑ z ∈ (Finset.univ : Finset (ZMod p × ZMod p)).map (boardEmbed p),
      (diagMod p v z)^k = 0 := by
  classical
  rw [Finset.sum_map, Fintype.sum_prod_type]
  have he (y : ZMod p) :
      (∑ x : ZMod p, diagMod p v (boardEmbed p (y,x)) ^ k) =
        ∑ x : ZMod p, x^k := by
    cases v
    · change (∑ x : ZMod p, (((x.val : ℤ) : ZMod p) - ((y.val : ℤ) : ZMod p))^k) = _
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_add_neg]
      exact Equiv.sum_comp (Equiv.addRight (-y)) (fun x : ZMod p => x^k)
    · change (∑ x : ZMod p, (((x.val : ℤ) : ZMod p) + ((y.val : ℤ) : ZMod p))^k) = _
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact Equiv.sum_comp (Equiv.addRight y) (fun x : ZMod p => x^k)
  simp_rw [he]
  simp [Finset.sum_const, ZMod.card, nsmul_eq_mul, ZMod.natCast_self]

theorem tiling_moment (p : ℕ) [Fact p.Prime] (tiles : Fin p → Finset Cell)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z : Cell, (∃ i, z∈tiles i) ↔
      0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (v : Bool) (k : ℕ) :
    ∑ i : Fin p, ∑ z∈tiles i, (diagMod p v z)^k = 0 := by
  classical
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin p))) tiles := by
    intro i hi j hj hij
    exact hd i j hij
  rw [← Finset.sum_biUnion hpw]
  have he : (Finset.univ : Finset (Fin p)).biUnion tiles =
      (Finset.univ : Finset (ZMod p × ZMod p)).map (boardEmbed p) := by
    ext z
    rw [boardEmbed_mem, ← hb]
    simp
  rw [he, board_moment]

theorem moment_of_uniform {p : ℕ} [Fact p.Prime] {α : Type*}
    (s : Finset α) (f : α → ZMod p)
    (h : ∀ r : ZMod p, (s.filter (fun x => f x = r)).card = 1)
    (k : ℕ) (hk : k < p-1) :
    ∑ x∈s, f x ^ k = 0 := by
  classical
  rw [← Finset.sum_fiberwise' s f (fun r => r^k)]
  simp only [Finset.sum_const, h, one_nsmul]
  apply FiniteField.sum_pow_lt_card_sub_one
  simpa [ZMod.card] using hk

-- Abstract orientation classification. A=0+, B=0-, C=1+, D=1-.
-- If the smaller order k is odd, all placements have one type;
-- if even all placements have one axis, but signs may differ.
theorem orientation_counts (p : ℕ) [Fact p.Prime] (hodd : p % 2 = 1)
    (a b c d : ℕ) (hs : a+b+c+d=p)
    (k : ℕ) (m : ZMod p) (hm : m ≠ 0)
    (h1 : (a : ZMod p)*m + (b : ZMod p)*((-1 : ZMod p)^k*m)=0)
    (h2 : (c : ZMod p)*m + (d : ZMod p)*((-1 : ZMod p)^k*m)=0) :
    (Even k ∧ (a+b=p ∨ c+d=p)) ∨
    (Odd k ∧ (a=p ∨ b=p ∨ c=p ∨ d=p)) := by
  rcases Nat.even_or_odd k with h | h
  · left; refine ⟨h, ?_⟩
    have hn : (-1 : ZMod p)^k=1 := h.neg_one_pow
    rw [hn, one_mul, ← add_mul, mul_eq_zero] at h1
    have ha : ((a+b : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add]
      exact h1.resolve_right hm
    exact even_counts p (a+b) (c+d) (by omega) ha
  · right; refine ⟨h, ?_⟩
    have hn : (-1 : ZMod p)^k = -1 := h.neg_one_pow
    rw [hn, neg_one_mul, mul_neg, ← sub_eq_add_neg, ← sub_mul, mul_eq_zero] at h1 h2
    exact odd_counts p a b c d hodd hs
      (sub_eq_zero.mp (h1.resolve_right hm)) (sub_eq_zero.mp (h2.resolve_right hm))

end OMA.RibbonCore

namespace OMA.RibbonCore
-- The class of each tile is encoded by a label: 0=A+, 1=A−, 2=B+, 3=B−.
def countClass {p : ℕ} (f : Fin p → Fin 4) (j : Fin 4) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter (fun i => f i=j)).card

theorem count_class_total {p : ℕ} (f : Fin p → Fin 4) :
    countClass f 0 + countClass f 1 + countClass f 2 + countClass f 3 = p := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin p))) (t := (Finset.univ : Finset (Fin 4)))
    (f := f) (fun _ _ => Finset.mem_univ _)
  have h' : p = ∑ j : Fin 4, countClass f j := by simpa [countClass] using h
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at h'
  simp at h'
  omega

def signalA (p k : ℕ) (m : ZMod p) (j : Fin 4) : ZMod p :=
  if j=0 then m else if j=1 then (-1 : ZMod p)^k*m else 0

def signalB (p k : ℕ) (m : ZMod p) (j : Fin 4) : ZMod p :=
  if j=2 then m else if j=3 then (-1 : ZMod p)^k*m else 0

theorem signalA_sum {p : ℕ} [Fact p.Prime] (k : ℕ) (m : ZMod p)
    (f : Fin p → Fin 4) :
    ∑ i, signalA p k m (f i) =
      (countClass f 0 : ZMod p)*m + (countClass f 1 : ZMod p)*((-1 : ZMod p)^k*m) := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ f (signalA p k m)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change ∑ j : Fin 4, (countClass f j : ZMod p)*signalA p k m j = _
  simp [Fin.sum_univ_succ, signalA]

theorem signalB_sum {p : ℕ} [Fact p.Prime] (k : ℕ) (m : ZMod p)
    (f : Fin p → Fin 4) :
    ∑ i, signalB p k m (f i) =
      (countClass f 2 : ZMod p)*m + (countClass f 3 : ZMod p)*((-1 : ZMod p)^k*m) := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ f (signalB p k m)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change ∑ j : Fin 4, (countClass f j : ZMod p)*signalB p k m j = _
  simp [Fin.sum_univ_succ, signalB]

theorem class_nonempty {p : ℕ} (f : Fin p → Fin 4) (i : Fin p) :
    0 < countClass f (f i) := by
  apply Finset.card_pos.mpr
  exact ⟨i, by simp [countClass]⟩

theorem class_all {p : ℕ} (f : Fin p → Fin 4) (j : Fin 4)
    (h : countClass f j = p) : ∀ i, f i = j := by
  have h' : ((Finset.univ : Finset (Fin p)).filter (fun i => f i=j)).card =
      (Finset.univ : Finset (Fin p)).card := by simpa [countClass] using h
  intro i
  exact Finset.card_filter_eq_iff.mp h' i (Finset.mem_univ _)

theorem common_axis_of_sum {p : ℕ} [Fact p.Prime] (hodd : p % 2=1)
    (k : ℕ) (m : ZMod p) (hm : m≠0) (f : Fin p → Fin 4)
    (hA : ∑ i, signalA p k m (f i)=0)
    (hB : ∑ i, signalB p k m (f i)=0) :
    (Even k ∧ ((∀ i, f i=0 ∨ f i=1) ∨ (∀ i, f i=2 ∨ f i=3))) ∨
    (Odd k ∧ ∃ j, ∀ i, f i=j) := by
  rw [signalA_sum] at hA
  rw [signalB_sum] at hB
  have ht := count_class_total f
  rcases orientation_counts p hodd _ _ _ _ ht k m hm hA hB with ⟨he,h⟩|⟨ho,h⟩
  · left; refine ⟨he,?_⟩
    rcases h with h|h
    · left; intro i
      have hpos := class_nonempty f i
      have hcases : f i = 0 ∨ f i = 1 ∨ f i = 2 ∨ f i = 3 := by
        generalize f i = x
        fin_cases x <;> simp
      rcases hcases with h0|h1|h2|h3
      · exact Or.inl h0
      · exact Or.inr h1
      · rw [h2] at hpos; omega
      · rw [h3] at hpos; omega
    · right; intro i
      have hpos := class_nonempty f i
      have hcases : f i = 0 ∨ f i = 1 ∨ f i = 2 ∨ f i = 3 := by
        generalize f i = x
        fin_cases x <;> simp
      rcases hcases with h0|h1|h2|h3
      · rw [h0] at hpos; omega
      · rw [h1] at hpos; omega
      · exact Or.inl h2
      · exact Or.inr h3
  · right; refine ⟨ho,?_⟩
    rcases h with h0|h1|h2|h3
    · exact ⟨0,class_all f 0 h0⟩
    · exact ⟨1,class_all f 1 h1⟩
    · exact ⟨2,class_all f 2 h2⟩
    · exact ⟨3,class_all f 3 h3⟩
end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

-- The two permissible affine maps with positive sign on x−y preserve the
-- corner type. No comparison of leg lengths is then needed.
theorem incompatible_corner_maps (s t : Finset Cell) (p : ℕ)
    (hSL : ∀ z∈s, z.1=0 ∨ z.2=(p:ℤ)-1)
    (hTL : ∀ z∈t, z.2=0 ∨ z.1=(p:ℤ)-1)
    (hSboard : ∀ z∈s, 0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hTboard : ∀ z∈t, 0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hc : (0,(p:ℤ)-1)∈s) (hNS : ¬ Straight s)
    (shift : Cell) (sw : Bool)
    (hmap : ∀ z∈s, (if sw then (shift.1-z.2,shift.2-z.1)
       else (shift.1+z.1,shift.2+z.2))∈t) : False := by
  have hA : ∃ a∈s, a.2 ≠ (p:ℤ)-1 := by
    by_contra! h
    exact hNS (Or.inr ⟨_,h⟩)
  have hB : ∃ b∈s, b.1 ≠ 0 := by
    by_contra! h
    exact hNS (Or.inl ⟨_,h⟩)
  obtain ⟨a,ha,hay⟩ := hA
  obtain ⟨b,hb,hbx⟩ := hB
  have hax : a.1 = 0 := (hSL a ha).resolve_right hay
  have hby : b.2 = (p:ℤ)-1 := (hSL b hb).resolve_left hbx
  have haB := hSboard a ha
  have hbB := hSboard b hb
  have hmA := hmap a ha
  have hmB := hmap b hb
  have hmC := hmap (0,(p:ℤ)-1) hc
  cases sw
  · simp only [Bool.false_eq_true, if_false] at hmA hmB hmC
    have hma := hTboard _ hmA
    have hmb := hTboard _ hmB
    have hmc := hTL _ hmC
    simp only [Prod.fst, Prod.snd] at hma hmb hmc
    rcases hmc with hmc | hmc <;> omega
  · simp only [if_true] at hmA hmB hmC
    have hma := hTboard _ hmA
    have hmb := hTboard _ hmB
    have hmc := hTL _ hmC
    simp only [Prod.fst, Prod.snd] at hma hmb hmc
    rcases hmc with hmc | hmc <;> omega

-- A positive arm has coordinates 1,...,b and no repeats.
theorem sum_twice_one_through (F : Type*) [Field F] (b : ℕ) :
    2 * (∑ j ∈ Finset.range b, (((j:ℕ):F)+1)) = (b:F)*((b:F)+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linear_combination ih

theorem top_left_arm (s : Finset Cell) (p : ℕ)
    (hc : SideConnected s) (hcard : s.card=p)
    (hinj : (s.image diagSum).card=s.card)
    (hboard : ∀ z ∈ s, 0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hcorner : (0,(p:ℤ)-1)∈s) (hNS : ¬ Straight s) :
    ∃ b : ℕ, 0<b ∧ b<p-1 ∧
      (s.filter (fun z => 0<z.1)).image Prod.fst =
        (Finset.range b).image (fun j : ℕ => (j:ℤ)+1) := by
  classical
  obtain ⟨m,hm⟩ := diagonal_image_interval s hc hinj
  have hL := top_left_corner_L s p hc hinj hboard hcorner
  have Hlev (z : Cell) (hz : z∈s) :
      m ≤ diagSum z ∧ diagSum z ≤ m+(p:ℤ)-1 := by
    have hh := Finset.mem_image_of_mem diagSum hz
    rw [hm, Finset.mem_Icc, hcard] at hh
    exact hh
  have Hcell (v : ℤ) (hv : m ≤ v ∧ v ≤ m + (p:ℤ) - 1) :
      ∃ z∈s, diagSum z=v := by
    apply Finset.mem_image.mp
    rw [hm, Finset.mem_Icc, hcard]
    exact hv
  have hlevC := Hlev _ hcorner
  simp only [diagSum, Prod.fst, Prod.snd, zero_add] at hlevC
  have hm0 : 0 < m := by
    by_contra! h
    apply hNS
    left
    refine ⟨0,fun z hz => ?_⟩
    have hB := hboard z hz
    have hq := Hlev z hz
    unfold diagSum at hq
    rcases hL z hz with he | he <;> omega
  have hm1 : m < (p:ℤ)-1 := by
    by_contra! h
    apply hNS
    right
    refine ⟨(p:ℤ)-1, fun z hz => ?_⟩
    have hB := hboard z hz
    have hq := Hlev z hz
    unfold diagSum at hq
    rcases hL z hz with he | he <;> omega
  refine ⟨m.toNat, by omega, by omega, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨z,hz,hzv⟩ := Finset.mem_image.mp hv
    have hz' := Finset.mem_filter.mp hz
    have hY := (hL z hz'.1).resolve_left (by omega : z.1 ≠ 0)
    have hh := Hlev z hz'.1
    unfold diagSum at hh
    apply Finset.mem_image.mpr
    refine ⟨(v-1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro hv
    obtain ⟨j,hj,hjv⟩ := Finset.mem_image.mp hv
    have hj' := Finset.mem_range.mp hj
    obtain ⟨z,hz,hq⟩ := Hcell (v+(p:ℤ)-1) (by omega)
    have hB := hboard z hz
    unfold diagSum at hq
    have hX : z.1=v := by
      rcases hL z hz with he | he <;> omega
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,by omega⟩,hX⟩

-- Draft: positive filtered fiber is injective; its image is the positive arm.
theorem top_left_first_x {p : ℕ} [Fact p.Prime] (s : Finset Cell)
    (hc : SideConnected s) (hcard : s.card=p)
    (hinj : (s.image diagSum).card=s.card)
    (hboard : ∀ z ∈ s, 0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hcorner : (0,(p:ℤ)-1)∈s) (hNS : ¬ Straight s) :
    2 * (∑ z∈s, (z.1 : ZMod p)) ≠ 0 := by
  classical
  obtain ⟨b,hb0,hb1,harm⟩ := top_left_arm s p hc hcard hinj hboard hcorner hNS
  have hL := top_left_corner_L s p hc hinj hboard hcorner
  have hInj : Set.InjOn Prod.fst (↑(s.filter (fun z => 0<z.1)) : Set Cell) := by
    intro x hx y hy he
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hxY := (hL x hx'.1).resolve_left (by omega : x.1≠0)
    have hyY := (hL y hy'.1).resolve_left (by omega : y.1≠0)
    exact Prod.ext he (hxY.trans hyY.symm)
  have hsum : (∑ z∈s, (z.1 : ZMod p)) = ∑ z∈s.filter (fun z => 0<z.1), (z.1 : ZMod p) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h : 0<z.1
    · simp [h]
    · have hz0 : z.1=0 := by have := hboard z hz; omega
      simp [h,hz0]
  have himg : (∑ v∈(s.filter (fun z => 0<z.1)).image Prod.fst, (v:ZMod p)) =
      ∑ z∈s.filter (fun z => 0<z.1), (z.1 : ZMod p) := Finset.sum_image (fun _ hx _ hy h => hInj hx hy h)
  rw [hsum, ← himg, harm, Finset.sum_image (fun _ _ _ _ h => by omega)]
  push_cast
  rw [sum_twice_one_through]
  apply mul_ne_zero
  · intro h
    have he : (b:ZMod p)=((0:ℕ):ZMod p) := by simpa using h
    rcases bounded_cast_eq p b 0 (by omega) (by omega) he <;> omega
  · intro h
    have he : ((b+1:ℕ):ZMod p)=((0:ℕ):ZMod p) := by push_cast; simpa using h
    rcases bounded_cast_eq p (b+1) 0 (by omega) (by omega) he <;> omega

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

theorem diagonal_image_interval_both (s : Finset Cell) (v : Bool) (hc : SideConnected s)
    (hinj : Set.InjOn (diag v) (s : Set Cell)) :
    ∃ m : ℤ, s.image (diag v) = Finset.Icc m (m+(s.card:ℤ)-1) := by
  classical
  let T := s.image (diag v)
  have hn : T.Nonempty := hc.1.image _
  let m := T.min' hn
  let M := T.max' hn
  have hm : m ∈ T := Finset.min'_mem T hn
  have hM : M ∈ T := Finset.max'_mem T hn
  obtain ⟨a,ha,hma⟩ := Finset.mem_image.mp hm
  obtain ⟨b,hb,hMb⟩ := Finset.mem_image.mp hM
  have heq : T = Finset.Icc m M := by
    ext z
    simp only [Finset.mem_Icc]
    constructor
    · intro hz
      exact ⟨Finset.min'_le T z hz, Finset.le_max' T z hz⟩
    · rintro ⟨hlo,hhi⟩
      obtain ⟨w,hw,hq⟩ := intervening_level (s : Set Cell) (sideRel s) (diag v)
        (side_diag_step_both s v) (fun _ _ h => ⟨h.1,h.2.1⟩)
        ha hb (hc.2 a ha b hb) z (by omega) (by omega)
      exact Finset.mem_image.mpr ⟨w,hw,hq⟩
  have hcard := congrArg Finset.card heq
  change (s.image (diag v)).card = (Finset.Icc m M).card at hcard
  rw [Finset.card_image_iff.mpr hinj, Int.card_Icc] at hcard
  have hle : m ≤ M := Finset.min'_le T M hM
  have hEnd : M = m+(s.card:ℤ)-1 := by omega
  exact ⟨m, by rw [← hEnd]; exact heq⟩

theorem diag_mod_inj_both (s : Finset Cell) (v : Bool) (p : ℕ) (hc : SideConnected s)
    (hcard : s.card=p) (hinj : Set.InjOn (diag v) (s : Set Cell)) :
    Set.InjOn (fun z : Cell => (diag v z : ZMod p)) (s : Set Cell) := by
  classical
  obtain ⟨m,hm⟩ := diagonal_image_interval_both s v hc hinj
  intro a ha b hb hab
  apply hinj ha hb
  have ha' : diag v a ∈ s.image (diag v) := Finset.mem_image_of_mem _ ha
  have hb' : diag v b ∈ s.image (diag v) := Finset.mem_image_of_mem _ hb
  rw [hm, Finset.mem_Icc, hcard] at ha' hb'
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hab
  rcases le_total (diag v a) (diag v b) with hl | hl
  · have hh := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0≤diag v b-diag v a)
      (by omega : diag v b-diag v a<(p:ℤ)) hd
    omega
  · have hd' : (p:ℤ) ∣ diag v a-diag v b := by convert Int.dvd_neg.mpr hd using 1 <;> ring
    have hh := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0≤diag v a-diag v b)
      (by omega : diag v a-diag v b<(p:ℤ)) hd'
    omega

theorem dmom_eq_diagMod (p : ℕ) (s : Finset Cell) (v : Bool) (k : ℕ) :
    dmom p s v k = ∑ z∈s, (diagMod p v z)^k := by
  cases v <;> simp [dmom,diag,diagMod,Int.cast_add,Int.cast_sub]

theorem dmom_tiling {p : ℕ} [Fact p.Prime] (tiles : Fin p → Finset Cell)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z : Cell, (∃ i, z∈tiles i) ↔
      0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (v : Bool) (k : ℕ) : ∑ i, dmom p (tiles i) v k = 0 := by
  simp_rw [dmom_eq_diagMod]
  exact tiling_moment p tiles hd hb v k

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

-- One orientation class is determined by the physical axis carrying the
-- nonzero leading moment, and the sign of that moment.
def classLabel (axis : Bool) (sgn : ℤ) : Fin 4 :=
  if axis then (if sgn=1 then 0 else 1) else (if sgn=1 then 2 else 3)

theorem common_uniform_axis {p : ℕ} [Fact p.Prime] (tiles : Fin p → Finset Cell)
    (ht : ∀ i, (tiles i).card=p ∧ SideConnected (tiles i))
    (hc : ∀ i j, Congruent (tiles i) (tiles j))
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z : Cell, (∃ i, z∈tiles i) ↔
      0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hodd : p%2=1) (i : Fin p) (v : Bool)
    (hinj : Set.InjOn (diag v) (tiles i : Set Cell))
    (hNS : ¬ Straight (tiles i)) :
    ∃ w : Bool, ∀ j, Set.InjOn (diag w) (tiles j : Set Cell) := by
  classical
  have hOther : ¬ Set.InjOn (fun z : Cell => (diag (!v) z : ZMod p)) (tiles i : Set Cell) := by
    intro hi
    have hi' : Set.InjOn (diag (!v)) (tiles i : Set Cell) := by
      intro a ha b hb he
      exact hi ha hb (congrArg (fun z : ℤ => (z:ZMod p)) he)
    apply hNS
    cases v
    · exact both_diagonals_straight _ (ht i).2 (show Set.InjOn diagSum _ from hi') (show Set.InjOn (fun z : Cell => z.1-z.2) _ from hinj)
    · exact both_diagonals_straight _ (ht i).2 (show Set.InjOn diagSum _ from hinj) (show Set.InjOn (fun z : Cell => z.1-z.2) _ from hi')
  obtain ⟨k0,hk0,hne0⟩ := exists_nonzero_dmom_of_not_injective (tiles i) (!v) (ht i).2 (ht i).1 hOther
  have hExists : ∃ k, k<p-1 ∧ dmom p (tiles i) (!v) k≠0 := ⟨k0,hk0,hne0⟩
  let k := Nat.find hExists
  have hk := Nat.find_spec hExists
  let m := dmom p (tiles i) (!v) k
  have hm : m≠0 := hk.2
  have hlow : ∀ j<k, dmom p (tiles i) (!v) j=0 := by
    intro j hj
    by_contra h
    exact (Nat.not_lt_of_ge (Nat.find_min' hExists ⟨by omega,h⟩)) hj
  have hu : ∀ j<p-1, dmom p (tiles i) v j=0 :=
    uniform_projection_moments (tiles i) v (ht i).1
      (diag_mod_inj_both (tiles i) v p (ht i).2 (ht i).1 hinj)
  have H := fun j => congruent_image (hc i j)
  choose a sx sy sw hx hy hmap using H
  let w : Fin p → Bool := fun j => diagAxis (sx j) (sy j) v
  let f : Fin p → Fin 4 := fun j =>
    classLabel (!w j) (diagSign (sx j) (sy j) (sw j) (!w j))
  have hw : ∀ j, Set.InjOn (diag (w j)) (tiles j : Set Cell) := by
    intro j
    rw [hmap j]
    apply diag_inj_place _ _ _ _ _ _ (hx j) (hy j)
    change Set.InjOn (diag (diagAxis (sx j) (sy j) (diagAxis (sx j) (sy j) v))) _
    rw [diagAxis_involutive]
    exact hinj
  have hax (j : Fin p) : diagAxis (sx j) (sy j) (!w j) = !v := by
    dsimp [w]
    by_cases h : sx j=sy j <;> cases v <;> simp [diagAxis,h]
  have hzero (j : Fin p) : dmom p (tiles j) (w j) k=0 :=
    uniform_projection_moments (tiles j) (w j) (ht j).1
      (diag_mod_inj_both (tiles j) (w j) p (ht j).2 (ht j).1 (hw j)) k hk.1
  have hnonzero (j : Fin p) : dmom p (tiles j) (!w j) k =
      (diagSign (sx j) (sy j) (sw j) (!w j) : ZMod p)^k*m := by
    rw [hmap j, dmom_place _ _ _ _ _ _ (hx j) (hy j) k (by rw [hax j]; exact hlow), hax j]
  have hA (j : Fin p) : dmom p (tiles j) true k = signalA p k m (f j) := by
    have hz := hzero j
    have hn := hnonzero j
    rcases diagSign_cases (sx j) (sy j) (sw j) (!w j) (hx j) (hy j) with hs|hs
    all_goals
      cases he : w j <;> simp only [he, Bool.not_false, Bool.not_true] at hz hn hs
      all_goals simp [f,classLabel,he,signalA,hs,hz,hn]
  have hB (j : Fin p) : dmom p (tiles j) false k = signalB p k m (f j) := by
    have hz := hzero j
    have hn := hnonzero j
    rcases diagSign_cases (sx j) (sy j) (sw j) (!w j) (hx j) (hy j) with hs|hs
    all_goals
      cases he : w j <;> simp only [he, Bool.not_false, Bool.not_true] at hz hn hs
      all_goals simp [f,classLabel,he,signalB,hs,hz,hn]
  have hAs := dmom_tiling tiles hd hb true k
  have hBs := dmom_tiling tiles hd hb false k
  simp_rw [hA] at hAs
  simp_rw [hB] at hBs
  have hCl := common_axis_of_sum hodd k m hm f hAs hBs
  have hclass (j : Fin p) : (f j=0 ∨ f j=1) ↔ w j=false := by
    cases h : w j
    · by_cases hs : diagSign (sx j) (sy j) (sw j) true=1 <;> simp [f,classLabel,h,hs]
    · by_cases hs : diagSign (sx j) (sy j) (sw j) false=1 <;> simp [f,classLabel,h,hs]
  rcases hCl with ⟨he,h⟩ | ⟨ho,l,hl⟩
  · rcases h with h|h
    · refine ⟨false,fun j => ?_⟩
      have hj := (hclass j).mp (h j)
      simpa [hj] using hw j
    · refine ⟨true,fun j => ?_⟩
      have hj : w j=true := by
        by_contra! hh
        have hh' : w j=false := Bool.eq_false_of_not_eq_true hh
        have hw' := (hclass j).mpr hh'
        rcases hw' with h0|h1 <;> rcases h j with h2|h3 <;> omega
      simpa [hj] using hw j
  · by_cases hh : l=0 ∨ l=1
    · refine ⟨false,fun j => ?_⟩
      have hj := (hclass j).mp (by rw [hl j]; exact hh)
      simpa [hj] using hw j
    · refine ⟨true,fun j => ?_⟩
      have hj : w j=true := by
        by_contra! hh'
        have hh'' : w j=false := Bool.eq_false_of_not_eq_true hh'
        have hcontr := (hclass j).mpr hh''
        rw [hl j] at hcontr
        exact hh hcontr
      simpa [hj] using hw j

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

def mirror (p : ℕ) (z : Cell) : Cell := (z.1,(p:ℤ)-1-z.2)

theorem mirror_involutive (p : ℕ) : Function.Involutive (mirror p) := by
  intro x
  apply Prod.ext
  · rfl
  · simp [mirror]

theorem mirror_mem (p : ℕ) (s : Finset Cell) (z : Cell) :
    z ∈ s.image (mirror p) ↔ mirror p z ∈ s := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    rwa [mirror_involutive p a]
  · intro h
    exact Finset.mem_image.mpr ⟨mirror p z,h,mirror_involutive p z⟩

theorem mirror_card (p : ℕ) (s : Finset Cell) :
    (s.image (mirror p)).card = s.card :=
  Finset.card_image_iff.mpr (mirror_involutive p).injective.injOn

theorem mirror_sideRel (p : ℕ) (s : Finset Cell) (a b : Cell)
    (h : sideRel s a b) : sideRel (s.image (mirror p)) (mirror p a) (mirror p b) := by
  refine ⟨Finset.mem_image_of_mem _ h.1, Finset.mem_image_of_mem _ h.2.1,?_⟩
  change |a.1-b.1| + |((p:ℤ)-1-a.2)-((p:ℤ)-1-b.2)| = 1
  rw [show ((p:ℤ)-1-a.2)-((p:ℤ)-1-b.2) = -(a.2-b.2) by ring,abs_neg]
  exact h.2.2

theorem mirror_connected (p : ℕ) (s : Finset Cell) (h : SideConnected s) :
    SideConnected (s.image (mirror p)) := by
  refine ⟨h.1.image _, ?_⟩
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  have hab : Relation.ReflTransGen (sideRel s) a b := h.2 a ha b hb
  change Relation.ReflTransGen (sideRel (s.image (mirror p))) (mirror p a) (mirror p b)
  clear ha hb
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (ih (Finset.mem_image_of_mem _ hstep.1)).tail (mirror_sideRel p s _ _ hstep)

theorem mirror_board_iff (p : ℕ) (z : Cell) :
    (0 ≤ (mirror p z).1 ∧ (mirror p z).1 < (p:ℤ) ∧
      0 ≤ (mirror p z).2 ∧ (mirror p z).2 < (p:ℤ)) ↔
    (0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ)) := by
  simp only [mirror]
  omega

theorem mirror_cover (p : ℕ) (tiles : Fin p → Finset Cell)
    (h : ∀ z : Cell, (∃ i, z ∈ tiles i) ↔
       0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ)) :
    ∀ z : Cell, (∃ i, z ∈ (tiles i).image (mirror p)) ↔
       0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ) := by
  intro z
  simp_rw [mirror_mem]
  exact (h (mirror p z)).trans (mirror_board_iff p z)

theorem mirror_disjoint (p : ℕ) {s t : Finset Cell} (h : Disjoint s t) :
    Disjoint (s.image (mirror p)) (t.image (mirror p)) := by
  rw [Finset.disjoint_left] at h ⊢
  intro z hz hz'
  exact h ((mirror_mem p s z).mp hz) ((mirror_mem p t z).mp hz')

-- Conjugate the signed/swap placement by the same board reflection on both tiles.
def reflectedShift (p : ℕ) (shift : Cell) (sx sy : ℤ) (swap : Bool) : Cell :=
  if swap then (shift.1 + sx*((p:ℤ)-1),(p:ℤ)-1-shift.2)
  else (shift.1,(p:ℤ)-1-shift.2-sy*((p:ℤ)-1))

def reflectedSign (swap : Bool) (s : ℤ) : ℤ :=
  if swap then -s else s

theorem reflectedSign_cases (swap : Bool) (s : ℤ)
    (h : s=1 ∨ s= -1) : reflectedSign swap s=1 ∨ reflectedSign swap s= -1 := by
  cases swap <;> rcases h with rfl | rfl <;> norm_num [reflectedSign]

theorem mirror_place (p : ℕ) (shift : Cell) (sx sy : ℤ) (swap : Bool) (z : Cell) :
    mirror p (place shift sx sy swap z) =
    place (reflectedShift p shift sx sy swap)
      (reflectedSign swap sx) (reflectedSign swap sy) swap (mirror p z) := by
  cases swap <;> apply Prod.ext <;>
    simp [mirror,place,reflectedShift,reflectedSign] <;> ring

theorem mirror_congruent (p : ℕ) {s t : Finset Cell} (h : Congruent s t) :
    Congruent (s.image (mirror p)) (t.image (mirror p)) := by
  obtain ⟨shift,sx,sy,swap,hsx,hsy,ht⟩ := h
  refine ⟨reflectedShift p shift sx sy swap, reflectedSign swap sx,
    reflectedSign swap sy, swap, reflectedSign_cases swap sx hsx,
    reflectedSign_cases swap sy hsy,?_⟩
  intro z
  change z ∈ t.image (mirror p) ↔
    ∃ x ∈ s.image (mirror p), z = place (reflectedShift p shift sx sy swap)
      (reflectedSign swap sx) (reflectedSign swap sy) swap x
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x,hx,hxy⟩ := (ht y).mp hy
    change y = place shift sx sy swap x at hxy
    subst y
    exact ⟨mirror p x, Finset.mem_image_of_mem _ hx, mirror_place p shift sx sy swap x⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [← mirror_place p shift sx sy swap x]
    apply Finset.mem_image_of_mem
    apply (ht (place shift sx sy swap x)).mpr
    exact ⟨x,hx,rfl⟩

theorem mirror_diag (p : ℕ) (z : Cell) :
    diag true (mirror p z) = diag false z + ((p:ℤ)-1) := by
  simp [diag,mirror]; ring

theorem mirror_diag_inj (p : ℕ) (s : Finset Cell)
    (hinj : Set.InjOn (diag false) (s : Set Cell)) :
    Set.InjOn (diag true) (s.image (mirror p) : Set Cell) := by
  intro x hx y hy hxy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  simp_rw [mirror_diag] at hxy
  exact congrArg (mirror p) (hinj ha hb (add_right_cancel hxy))

theorem mirror_straight (p : ℕ) (s : Finset Cell) :
    Straight (s.image (mirror p)) ↔ Straight s := by
  have hmap : mirror p = place (0,(p:ℤ)-1) 1 (-1) false := by
    funext z
    apply Prod.ext <;> simp [mirror,place] <;> ring
  constructor
  · intro h
    have h' := straight_image (s.image (mirror p)) (0,(p:ℤ)-1) 1 (-1) false h
    rw [← hmap, Finset.image_image] at h'
    have hf : mirror p ∘ mirror p = id := funext (mirror_involutive p)
    rw [hf, Finset.image_id] at h'
    exact h'
  · intro h
    rw [hmap]
    exact straight_image s (0,(p:ℤ)-1) 1 (-1) false h

end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

-- Final contradiction when the common physical injective diagonal is x+y.
theorem common_sum_axis_straight {p : ℕ} [Fact p.Prime]
    (tiles : Fin p → Finset Cell)
    (ht : ∀ i, (tiles i).card=p ∧ SideConnected (tiles i))
    (hc : ∀ i j, Congruent (tiles i) (tiles j))
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z : Cell, (∃ i, z∈tiles i) ↔
      0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hodd : p%2=1)
    (hinj : ∀ j, Set.InjOn (diag true) (tiles j : Set Cell)) :
    ∀ i, Straight (tiles i) := by
  classical
  have hp2 := (Fact.out (p := p.Prime)).two_le
  have hp : 2 < p := by omega
  have hB (j : Fin p) (z : Cell) (hz : z∈tiles j) :
      0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ) := (hb z).mp ⟨j,hz⟩
  have hIc (j : Fin p) : ((tiles j).image diagSum).card = (tiles j).card := by
    apply Finset.card_image_iff.mpr
    exact hinj j
  obtain ⟨a,ha⟩ := (hb (0,(p:ℤ)-1)).mpr (by simp; omega)
  obtain ⟨b,hb'⟩ := (hb ((p:ℤ)-1,0)).mpr (by simp; omega)
  intro i
  by_contra hNi
  have hNa : ¬ Straight (tiles a) := by
    intro hs
    apply hNi
    exact straight_congruent hs (hc a i)
  have hTL := top_left_corner_L (tiles a) p (ht a).2 (hIc a) (hB a) ha
  have hBR := bottom_right_corner_L (tiles b) p (ht b).2 (hIc b) (hB b) hb'
  have hX := top_left_first_x (tiles a) (ht a).2 (ht a).1 (hIc a) (hB a) ha hNa
  have hu (j : Fin p) : ∀ k<p-1, dmom p (tiles j) true k=0 :=
    uniform_projection_moments (tiles j) true (ht j).1
      (diag_mod_inj_both (tiles j) true p (ht j).2 (ht j).1 (hinj j))
  let m := dmom p (tiles a) false 1
  have hm : m≠0 := by
    intro hm0
    have hU := hu a 1 (by omega)
    dsimp [m,dmom,diag] at hm0
    simp only [pow_one, Int.cast_sub, Finset.sum_sub_distrib] at hm0
    dsimp [dmom,diag] at hU
    simp only [pow_one, Int.cast_add, Finset.sum_add_distrib] at hU
    apply hX
    linear_combination hU + hm0
  have hlow (v : Bool) : ∀ k<1, dmom p (tiles a) v k=0 := by
    intro k hk
    have hk0 : k=0 := by omega
    subst k
    simp [dmom,(ht a).1]
  have H := fun j => congruent_image (hc a j)
  choose t sx sy sw hx hy hmap using H
  have hax (j : Fin p) : sx j=sy j := by
    by_contra hn
    have hT := hu j 1 (by omega)
    have hh : diagAxis (sx j) (sy j) true=false := by simp [diagAxis,hn]
    rw [hmap j, dmom_place _ _ _ _ _ _ (hx j) (hy j) 1
      (by rw [hh]; exact hlow false), hh] at hT
    simp only [pow_one] at hT
    rcases diagSign_cases (sx j) (sy j) (sw j) true (hx j) (hy j) with hs|hs <;>
      rw [hs] at hT <;> exact hm (by simpa [m] using hT)
  have hS (j : Fin p) : dmom p (tiles j) false 1 =
      (diagSign (sx j) (sy j) (sw j) false : ZMod p)*m := by
    have hh : diagAxis (sx j) (sy j) false=false := by simp [diagAxis,hax j]
    rw [hmap j, dmom_place _ _ _ _ _ _ (hx j) (hy j) 1
      (by rw [hh]; exact hlow false), hh, pow_one]
  let f : Fin p → Fin 4 := fun j => classLabel false (diagSign (sx j) (sy j) (sw j) false)
  have hA (j : Fin p) : dmom p (tiles j) true 1 = signalA p 1 m (f j) := by
    rw [hu j 1 (by omega)]
    by_cases h : diagSign (sx j) (sy j) (sw j) false=1 <;>
      simp [f,classLabel,h,signalA]
  have hC (j : Fin p) : dmom p (tiles j) false 1 = signalB p 1 m (f j) := by
    rw [hS j]
    rcases diagSign_cases (sx j) (sy j) (sw j) false (hx j) (hy j) with hs|hs <;>
      simp [f,classLabel,hs,signalB]
  have hAs := dmom_tiling tiles hd hb true 1
  have hBs := dmom_tiling tiles hd hb false 1
  simp_rw [hA] at hAs
  simp_rw [hC] at hBs
  have hCl := common_axis_of_sum hodd 1 m hm f hAs hBs
  have hsigna : diagSign (sx a) (sy a) (sw a) false=1 := by
    rcases diagSign_cases (sx a) (sy a) (sw a) false (hx a) (hy a) with hs|hs
    · exact hs
    · have he : (m:ZMod p) = -m := by simpa [m,hs] using hS a
      have hmul : (2:ZMod p)*m=0 := by linear_combination he
      have htwo : (2:ZMod p) ≠ 0 := by
        intro hn
        have hh : ((2:ℕ):ZMod p)=((0:ℕ):ZMod p) := by simpa using hn
        rcases bounded_cast_eq p 2 0 (by omega) (by omega) hh with hh|hh|hh <;> omega
      exact False.elim ((mul_ne_zero htwo hm) hmul)
  have hfa : f a=2 := by simp [f,classLabel,hsigna]
  have hfb : f b=2 := by
    rcases hCl with ⟨he,_⟩ | ⟨_,l,hl⟩
    · norm_num at he
    · exact (hl b).trans ((hl a).symm.trans hfa)
  have hsignb : diagSign (sx b) (sy b) (sw b) false=1 := by
    by_contra h
    simp [f,classLabel,h] at hfb
  have hmapb : ∀ z∈tiles a,
      (if sw b then ((t b).1-z.2,(t b).2-z.1)
       else ((t b).1+z.1,(t b).2+z.2))∈tiles b := by
    intro z hz
    rw [hmap b]
    have hh := hax b
    -- place is the actual affine placement map from transport suffix.
    have hpz := Finset.mem_image_of_mem (place (t b) (sx b) (sy b) (sw b)) hz
    have hSY : sy b=sx b := hh.symm
    rcases hx b with hs|hs
    · cases he : sw b
      · simpa [place,he,hSY,hs] using hpz
      · have hn : (-1:ℤ)=1 := by simpa [diagSign,he,hSY,hs] using hsignb
        omega
    · cases he : sw b
      · have hn : (-1:ℤ)=1 := by simpa [diagSign,he,hSY,hs] using hsignb
        omega
      · simpa [place,he,hSY,hs,sub_eq_add_neg] using hpz
  exact incompatible_corner_maps (tiles a) (tiles b) p hTL hBR
    (hB a) (hB b) ha hNa (t b) (sw b) hmapb
end OMA.RibbonCore

namespace OMA.RibbonCore
open OMA.S_mo_487157

theorem ribbon_main (p : ℕ) (tiles : Fin p → Finset Cell) (hp : p.Prime) (hp5 : 5≤p)
    (ht : ∀ i, (tiles i).card = p ∧ SideConnected (tiles i))
    (hc : ∀ i j, Congruent (tiles i) (tiles j))
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z : Cell, (∃ i, z∈tiles i) ↔
      0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hex : ∃ (i : Fin p) (v : Bool), p ≤ ((tiles i).image (fun z => if v then z.1+z.2 else z.1-z.2)).card) :
    ∀ i, Straight (tiles i) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hodd : p%2=1 := by
    obtain ⟨n,hn⟩ := hp.odd_of_ne_two (by omega)
    omega
  obtain ⟨i,v,hc'⟩ := hex
  by_cases hs : Straight (tiles i)
  · exact fun j => straight_congruent hs (hc i j)
  have hh : ((tiles i).image (diag v)).card = (tiles i).card := by
    have hle := Finset.card_image_le (s := tiles i) (f := diag v)
    change p ≤ ((tiles i).image (diag v)).card at hc'
    have hcard := (ht i).1
    omega
  have hi := Finset.card_image_iff.mp hh
  obtain ⟨w,hw⟩ := common_uniform_axis tiles ht hc hd hb hodd i v hi hs
  cases w
  · let ts : Fin p → Finset Cell := fun j => (tiles j).image (mirror p)
    have hts : ∀ j, (ts j).card=p ∧ SideConnected (ts j) := fun j =>
      ⟨(mirror_card p (tiles j)).trans (ht j).1,mirror_connected p (tiles j) (ht j).2⟩
    have hcs : ∀ j l, Congruent (ts j) (ts l) := fun j l => mirror_congruent p (hc j l)
    have hds : ∀ j l, j≠l → Disjoint (ts j) (ts l) := fun j l h => mirror_disjoint p (hd j l h)
    have hbs : ∀ z : Cell, (∃ j,z∈ts j) ↔ 0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ) :=
      mirror_cover p tiles hb
    have his : ∀ j, Set.InjOn (diag true) (ts j : Set Cell) := fun j => mirror_diag_inj p (tiles j) (hw j)
    intro j
    exact (mirror_straight p (tiles j)).mp (common_sum_axis_straight ts hts hcs hds hbs hodd his j)
  · exact common_sum_axis_straight tiles ht hc hd hb hodd hw

end OMA.RibbonCore


theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact OMA.RibbonCore.ribbon_main
