import OMAReductions.R_Erdos241_erdos_241_R1

-- Reduction Erdos241.erdos_241.R1.H2.R3 of step Erdos241.erdos_241.R1.H2
-- Credit: @kumagi

/-!
# Cyclic pair energy and the signed support of a B₃ set

Write k for the cardinality of A, and S for the integer values a+b−c
with c distinct from both summands. For a cyclic window of length L,
W(z) counts coincidences of z+i with d+j modulo N, with d in A and
both offsets in the window. The finite inequality proved below is

  (k²L)² ≤ N (2 ∑_{z in S} W(z) + 2k ∑_{a in A} W(a)).

The first sum counts each signed value just once, before reduction
modulo N. The second term pays for cancellations. At L about k^(3/2)
the two estimates concern the cyclic pair gaps of A and the local
density of S as seen from A. The first is proved in sparse_gaps.
The sharp density bound for S remains open.
-/

namespace OMA.R_Erdos241_erdos_241_R1_H2_R3

open Finset Filter Asymptotics

lemma neg_unique {A : Finset ℕ} (h : (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v))
    {a b c d e f : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A) (hca : c ≠ a) (hcb : c ≠ b)
    (eq : (a:ℤ) + b - c = (d:ℤ) + e - f) :
    c = f ∧ ((a = d ∧ b = e) ∨ (a = e ∧ b = d)) := by
  have hu := h (f ::ₘ a ::ₘ b ::ₘ 0) (c ::ₘ d ::ₘ e ::ₘ 0) (by simp) (by simp)
    (by simp [ha,hb,hf]) (by simp [hc,hd,he]) (by simp; omega)
  have hp : c ∈ f ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℕ) := by rw [hu]; simp
  have hcf : c = f := by simpa [hca,hcb] using hp
  subst f
  have hm := (Multiset.cons_inj_right _).mp hu
  have hx : a ∈ d ::ₘ e ::ₘ (0 : Multiset ℕ) := by rw [← hm]; simp
  simp at hx
  exact ⟨rfl, by omega⟩

lemma support_bound (A : Finset ℕ) (h : (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v))
    (w : ℤ → ℝ) (hw : ∀ z, 0 ≤ w z) :
    let T := (A ×ˢ A ×ˢ A).filter fun t => t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
    let g := fun t : ℕ × ℕ × ℕ => (t.1:ℤ) + t.2.1 - t.2.2
    (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, w ((a:ℤ)+b-c)) ≤
      2 * (∑ z ∈ T.image g, w z) + 2 * A.card * ∑ a ∈ A, w a := by
  intro T g
  have small (z) (hz : z ∈ T.image g) : (T.filter (fun t => g t = z)).card ≤ 2 := by
    obtain ⟨⟨d,e,f⟩,ht,rfl⟩ := mem_image.mp hz
    have sub : T.filter (fun t => g t = g (d,e,f)) ⊆ {(d,e,f),(e,d,f)} := by
      rintro ⟨a,b,c⟩ hp
      simp only [T,mem_filter,mem_product] at ht hp
      obtain ⟨⟨⟨ha,hb,hc⟩,hca,hcb⟩,heq⟩ := hp
      obtain ⟨rfl,hp⟩ := neg_unique h ha hb hc ht.1.1 ht.1.2.1 ht.1.2.2 hca hcb heq
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    exact (card_le_card sub).trans (card_le_two)
  have hs : (∑ t ∈ T, w (g t)) ≤ 2 * ∑ z ∈ T.image g, w z := by
    rw [← sum_fiberwise_of_maps_to (g := g)
      (show ∀ t ∈ T, g t ∈ T.image g from fun t ht => mem_image_of_mem g ht), mul_sum]
    refine sum_le_sum fun z hz => ?_
    calc
      _ = ∑ _t ∈ T.filter (fun t => g t = z), w z :=
        sum_congr rfl fun t ht => congrArg w (mem_filter.mp ht).2
      _ ≤ 2*w z := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast small z hz) (hw z)
  have exactSum (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) :
      (∑ c ∈ A, w ((a:ℤ)+b-c)) ≤
        (∑ c ∈ A, if c ≠ a ∧ c ≠ b then w ((a:ℤ)+b-c) else 0) + w b + w a := by
    have hv : (∑ c ∈ A, w ((a:ℤ)+b-c)) ≤ ∑ c ∈ A,
        ((if c ≠ a ∧ c ≠ b then w ((a:ℤ)+b-c) else 0) +
          (if c = a then w b else 0) + (if c = b then w a else 0)) := by
      apply sum_le_sum
      intro c _
      by_cases hca : c = a
      · subst c
        simp only [ne_eq, not_true_eq_false, false_and, if_false, if_true,
          add_sub_cancel_left, zero_add]
        exact le_add_of_nonneg_right (ite_nonneg (hw _) le_rfl)
      by_cases hcb : c = b
      · subst c; simp [hca]
      simp [hca,hcb]
    simpa [sum_add_distrib, ha, hb] using hv
  unfold T at hs
  rw [sum_filter] at hs
  simp only [sum_product, g] at hs
  have hsum := sum_le_sum (s := A) fun a ha =>
    sum_le_sum (s := A) fun b hb => exactSum a b ha hb
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  linarith only [hs, hsum]


lemma collision {α : Type} (P : Finset α) (N : ℕ) [NeZero N] (g : α → ZMod N) :
    (P.card : ℝ)^2 ≤ (N:ℝ) *
      ∑ x ∈ P, ∑ y ∈ P, if g x = g y then (1:ℝ) else 0 := by
  let c := fun r => ∑ y ∈ P, if r = g y then (1:ℝ) else 0
  have hc (r : ZMod N) : c r = ((P.filter (fun y => g y = r)).card : ℝ) := by
    simp [c, eq_comm]
  have ht : ∑ r, c r = (P.card:ℝ) := by
    unfold c
    rw [sum_comm]
    simp
  have hq : (∑ r, c r ^ 2) = ∑ x ∈ P, c (g x) := by
    rw [← sum_fiberwise P g (fun x => c (g x))]
    refine sum_congr rfl fun r _ => ?_
    calc
      _ = ∑ _x ∈ P.filter (fun x => g x = r), c r := by
        rw [sum_const, nsmul_eq_mul, ← hc, sq]
      _ = _ := sum_congr rfl fun x hx => congrArg c (mem_filter.mp hx).2.symm
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod N)) (fun _ => (1:ℝ)) c
  simpa only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, ht, hq] using h

lemma window (A : Finset ℕ) (N L : ℕ) (hn : 0 < N)
    (h : (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v)) :
    let T := (A ×ˢ A ×ˢ A).filter fun t => t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
    let g := fun t : ℕ × ℕ × ℕ => (t.1:ℤ) + t.2.1 - t.2.2
    let W := fun z : ℤ => ∑ i ∈ range L, ∑ d ∈ A, ∑ j ∈ range L,
      if (z : ZMod N) + i = (d : ZMod N) + j then (1:ℝ) else 0
    ((A.card : ℝ)^2 * L)^2 ≤ (N:ℝ) *
      (2 * (∑ z ∈ T.image g, W z) + 2 * A.card * ∑ a ∈ A, W a) := by
  intro T g W
  have : NeZero N := ⟨hn.ne'⟩
  have hW (z : ℤ) : 0 ≤ W z := by
    unfold W
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      ite_nonneg zero_le_one le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (support_bound A h W hW) (Nat.cast_nonneg N))
  let slot := fun t : ℕ × ℕ × ℕ => (t.1:ZMod N) + t.2.1 + t.2.2
  have hlow := collision (A ×ˢ A ×ˢ range L) N slot
  simp only [card_product, card_range, Nat.cast_mul, sum_product, slot] at hlow
  rw [sq (A.card : ℝ), mul_assoc]
  refine hlow.trans_eq ?_
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
  have he : ((a:ZMod N) + b + i = (c:ZMod N) + d + j) ↔
      (((a:ℤ)+b-c : ℤ) : ZMod N) + i = (d:ZMod N) + j := by
    push_cast
    constructor <;> intro hh <;> linear_combination hh
  exact if_congr he rfl rfl



/-- Local concentration of differences, uniform in the center t.
Translate every pair from the strip by each element of the fullest
radius-L interval. The resulting signed sums lie in one radius-2L
interval. Its cancellation contribution costs at most 4km, where m
is the maximum interval population. -/
lemma strip_bound (A : Finset ℕ) (h : (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v))
    (L : ℕ) (t : ℤ) :
    (∑ a ∈ A, ∑ c ∈ A, if |(a:ℤ)-c-t| ≤ L then (1:ℝ) else 0) ≤
      4*A.card + Real.sqrt ((A.card:ℝ)*(8*L+2)) := by
  let B (z : ℤ) := A.filter fun b : ℕ => |(b:ℤ)-z| ≤ L
  have hbd : BddAbove (Set.range fun z => (B z).card) := by
    refine ⟨A.card, ?_⟩
    rintro _ ⟨z,rfl⟩
    exact card_filter_le _ _
  obtain ⟨z,hz⟩ := Nat.sSup_mem (Set.range_nonempty (fun z => (B z).card)) hbd
  let m := ((B z).card:ℝ)
  let P := ∑ a ∈ A, ∑ c ∈ A, if |(a:ℤ)-c-t| ≤ L then (1:ℝ) else 0
  have pop (y : ℤ) : (∑ b ∈ A, if |(b:ℤ)-y| ≤ L then (1:ℝ) else 0) ≤ m := by
    rw [sum_boole]
    have hc : (B y).card ≤ (B z).card := (le_csSup hbd (Set.mem_range_self y)).trans_eq hz.symm
    simpa only [B, m] using (Nat.cast_le (α := ℝ)).mpr hc
  have hp : P ≤ A.card * m := by
    calc
      _ ≤ ∑ _a ∈ A, m := by
        refine sum_le_sum fun a _ => ?_
        have he (c : ℕ) : |(a:ℤ)-c-t| = |(c:ℤ)-(a-t)| := by
          rw [← abs_neg ((a:ℤ)-c-t)]; congr 1; ring
        simpa only [he] using pop (a-t)
      _ = _ := by simp
  let w := fun s : ℤ => if |s-(z+t)| ≤ 2*L then (1:ℝ) else 0
  have hw (s) : 0 ≤ w s := ite_nonneg zero_le_one le_rfl
  have hu (S : Finset ℤ) : ∑ s ∈ S, w s ≤ 4*(L:ℝ)+1 := by
    unfold w
    rw [sum_boole]
    have hc : (S.filter fun s => |s-(z+t)| ≤ 2*(L:ℤ)) ⊆
        Icc (z+t-2*L) (z+t+2*L) := by
      intro s hs
      have := abs_le.mp (mem_filter.mp hs).2
      rw [mem_Icc]
      omega
    have hc' := card_le_card hc
    rw [Int.card_Icc] at hc'
    exact_mod_cast (show (S.filter fun s => |s-(z+t)| ≤ 2*(L:ℤ)).card ≤ 4*L+1 by omega)
  have hd : (∑ a ∈ A, w a) ≤ 2*m := by
    have hpop := add_le_add (pop (z+t-L)) (pop (z+t+L))
    rw [← sum_add_distrib, ← two_mul] at hpop
    refine le_trans (sum_le_sum ?_) hpop
    intro a _
    unfold w
    split_ifs <;> norm_num
    all_goals simp only [abs_le] at *; omega
  have hs : P * m ≤ ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, w ((a:ℤ)+b-c) := by
    have hm : m = ∑ b ∈ A, if |(b:ℤ)-z| ≤ L then (1:ℝ) else 0 := by
      rw [sum_boole]
    rw [hm]
    unfold P
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun c _ => ?_
    split_ifs with h₁ h₂
    · have h₃ := abs_le.mp h₁
      have h₄ := abs_le.mp h₂
      have hh : |(a:ℤ)+b-c-(z+t)| ≤ 2*L := abs_le.mpr (by omega)
      simp [w,hh]
    all_goals simpa using hw ((a:ℤ)+b-c)
  have hbound : P*m ≤ 8*(L:ℝ)+2 + 4*A.card*m := by
    have ht := hs.trans (support_bound A h w hw)
    have hu' := hu (((A ×ˢ A ×ˢ A).filter fun t => t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1).image
      fun t => (t.1:ℤ) + t.2.1 - t.2.2)
    linarith only [ht,hu',mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) A.card)]
  change P ≤ _
  by_contra! hn
  have hgt : Real.sqrt ((A.card:ℝ)*(8*L+2)) < P - 4*A.card := by linarith
  have hpos := Real.sqrt_nonneg ((A.card:ℝ)*(8*L+2))
  have hsq := mul_self_lt_mul_self hpos hgt
  rw [← sq, Real.sq_sqrt (by positivity)] at hsq
  have hcross := mul_le_mul_of_nonneg_left hp (show 0 ≤ P-4*A.card by linarith)
  have hscale := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) A.card)
  nlinarith only [hsq, hcross, hscale, mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card)
    (hpos.trans hgt.le)]


lemma residue_strip {a d i j N L : ℕ} (ha : a ≤ N) (hd : d ≤ N)
    (hi : i < L) (hj : j < L) (hl : L ≤ N)
    (he : (a:ZMod N) + i = (d:ZMod N) + j) :
    |(a:ℤ)-d-0| ≤ L ∨ |(a:ℤ)-d-N| ≤ L ∨ |(a:ℤ)-d-(-(N:ℤ))| ≤ L := by
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq] at he
  have red (m : ℕ) (hm : m < 2*N) : m % N = m ∨ N ≤ m ∧ m % N = m-N := by
    by_cases h : m < N
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · exact Or.inr ⟨by omega, (Nat.mod_eq_sub_mod (by omega : m ≥ N)).trans (Nat.mod_eq_of_lt (by omega))⟩
  have hm := red (a+i) (by omega)
  have hn := red (d+j) (by omega)
  simp only [abs_le]
  omega

lemma cyclic_gap_bound (A : Finset ℕ) (N L : ℕ) (ha : A ⊆ Icc 1 N) (hl : L ≤ N)
    (h : (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v)) :
    let W := fun z : ℤ => ∑ i ∈ range L, ∑ d ∈ A, ∑ j ∈ range L,
      if (z : ZMod N) + i = (d : ZMod N) + j then (1:ℝ) else 0
    (∑ a ∈ A, W a) ≤ 3 * L * (4*A.card + Real.sqrt ((A.card:ℝ)*(8*L+2))) := by
  intro W
  let b (t : ℤ) (a d : ℕ) := if |(a:ℤ)-d-t| ≤ L then (1:ℝ) else 0
  have one (a : ℕ) (h₁ : a ∈ A) (i : ℕ) (hi : i ∈ range L) (d : ℕ) (h₂ : d ∈ A) :
      (∑ j ∈ range L, if (a:ZMod N) + i = (d:ZMod N) + j then (1:ℝ) else 0) ≤
        b 0 a d + b N a d + b (-(N:ℤ)) a d := by
    let S := (range L).filter fun j : ℕ => (a:ZMod N) + i = (d:ZMod N) + j
    have hs : S.card ≤ 1 := by
      rw [card_le_one]
      intro j hj k hk
      obtain ⟨hj',ej⟩ := mem_filter.mp hj
      obtain ⟨hk',ek⟩ := mem_filter.mp hk
      have he := add_left_cancel (ej.symm.trans ek)
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt ((mem_range.mp hj').trans_le hl),
        Nat.mod_eq_of_lt ((mem_range.mp hk').trans_le hl)] at he
      exact he
    rw [sum_boole]
    change (S.card:ℝ) ≤ _
    have hb : ∀ t, 0 ≤ b t a d := fun _ => ite_nonneg zero_le_one le_rfl
    by_cases hS : S.Nonempty
    · obtain ⟨j,hj⟩ := hS
      obtain ⟨hj',he⟩ := mem_filter.mp hj
      have hx : (S.card:ℝ) ≤ 1 := by exact_mod_cast hs
      have hh := residue_strip (mem_Icc.mp (ha h₁)).2 (mem_Icc.mp (ha h₂)).2
        (mem_range.mp hi) (mem_range.mp hj') hl he
      have hy (t : ℤ) (ht : |(a:ℤ)-d-t| ≤ L) : b t a d = 1 := if_pos ht
      rcases hh with h₀|h₀|h₀ <;>
        linarith only [hx, hy _ h₀, hb 0, hb N, hb (-(N:ℤ))]
    · rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
      exact add_nonneg (add_nonneg (hb _) (hb _)) (hb _)
  have hall : (∑ a ∈ A, W a) ≤ ∑ a ∈ A, ∑ i ∈ range L, ∑ d ∈ A,
      (b 0 a d + b N a d + b (-(N:ℤ)) a d) := by
    refine sum_le_sum fun a h₁ => sum_le_sum fun i hi => sum_le_sum fun d h₂ => ?_
    simpa only [Int.cast_natCast] using one a h₁ i hi d h₂
  have hp (t : ℤ) : (∑ a ∈ A, ∑ d ∈ A, b t a d) ≤
      4*A.card + Real.sqrt ((A.card:ℝ)*(8*L+2)) := strip_bound A h L t
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at hall
  have hsum := add_le_add (add_le_add (hp 0) (hp N)) (hp (-(N:ℤ)))
  linarith only [hall, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) L)]

/-- Sparsity of short cyclic gaps. The diagonal contributes kL. -/
def H1 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ => (1:ℝ)) ∧ (∀ N, 0 ≤ ε N) ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
    N ≤ A.card ^ 3 →
    let L := A.card * (Nat.sqrt A.card + 1)
    let W := fun z : ℤ => ∑ i ∈ range L, ∑ d ∈ A, ∑ j ∈ range L,
      if (z : ZMod N) + i = (d : ZMod N) + j then (1:ℝ) else 0
    (∑ a ∈ A, W a) ≤ ε N * (L:ℝ)^2


lemma fits_window (N : ℕ) (A : Finset ℕ) (ha : A ⊆ Icc 1 N) (h : (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v))
    (hk : 32 ≤ A.card) : A.card * (Nat.sqrt A.card + 1) ≤ N := by
  have hstrip := strip_bound A h N 0
  have all (a : ℕ) (h₁ : a ∈ A) (c : ℕ) (h₂ : c ∈ A) : |(a:ℤ)-c-0| ≤ N := by
    have := (mem_Icc.mp (ha h₁)).2
    have := (mem_Icc.mp (ha h₂)).2
    rw [abs_le]; omega
  have he : (∑ a ∈ A, ∑ c ∈ A, if |(a:ℤ)-c-0| ≤ N then (1:ℝ) else 0) =
      (A.card:ℝ)^2 := by
    calc
      _ = ∑ _a ∈ A, ∑ _c ∈ A, (1:ℝ) :=
        sum_congr rfl fun a h₁ => sum_congr rfl fun c h₂ => if_pos (all a h₁ c h₂)
      _ = _ := by simp [sq]
  rw [he] at hstrip
  apply le_trans (Nat.mul_le_mul_left A.card (Nat.sqrt_lt_self (by omega)))
  by_contra! bad
  let k := (A.card:ℝ)
  have hk' : 32 ≤ k := by unfold k; exact_mod_cast hk
  have hs : k^2/2 ≤ Real.sqrt (k*(8*N+2)) := by
    change k^2 ≤ 4*k + Real.sqrt (k*(8*N+2)) at hstrip
    nlinarith
  have hsq := mul_self_le_mul_self (show 0 ≤ k^2/2 by positivity) hs
  rw [← sq (Real.sqrt _), Real.sq_sqrt (by positivity)] at hsq
  have hgt : 8*N+2 < k^3/4 := by
    have hbig := mul_le_mul_of_nonneg_right (show 32 ≤ k by exact hk') (sq_nonneg k)
    have hmore : (N:ℝ) + 1 ≤ k*k := by
      unfold k; exact_mod_cast (show N+1 ≤ A.card*A.card from bad)
    linarith
  linarith only [hsq, mul_lt_mul_of_pos_left hgt (show 0 < k by linarith)]

lemma scale_error {k L d : ℝ} (hl : 1 ≤ L) (hd : 0 < d)
    (hkd : k*d ≤ L) :
    3 * L * (4*k + Real.sqrt (k*(8*L+2))) ≤
      (12/d + 3 * Real.sqrt (10/d))*L^2 := by
  have hpos : 0 < L := by linarith
  have ha : k ≤ L/d := (le_div_iff₀ hd).mpr hkd
  have he : k*(8*L+2) ≤ 10/d*L^2 := by
    calc
      _ ≤ (L/d)*(10*L) := mul_le_mul ha (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (show 0 ≤ 10/d by positivity), Real.sqrt_sq hpos.le] at hs
  calc
    _ ≤ 3 * L * (4*(L/d) + Real.sqrt (10/d)*L) := by gcongr
    _ = _ := by ring

/-- The gap input follows from the finite strip estimate. This leaves
only the signed-support occupancy estimate as a mathematical assumption. -/
lemma sparse_gaps : H1 := by
  let d := fun n : ℕ => (n.sqrt.sqrt.sqrt : ℝ) + 1
  have ht : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (m*m)] with n hn
    exact le_of_not_gt (fun h => (Nat.sqrt_lt.mp h).not_ge hn)
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n.sqrt.sqrt.sqrt : ℝ))
    · intro n; unfold d; linarith
    · exact tendsto_natCast_atTop_atTop.comp (ht.comp (ht.comp ht))
  refine ⟨fun n => 12/d n + 3 * Real.sqrt (10/d n), (isLittleO_one_iff ℝ).mpr ?_,
    fun n => by unfold d; positivity, ?_⟩
  · simpa using (hd.const_div_atTop 12).add (((hd.const_div_atTop 10).sqrt).const_mul 3)
  filter_upwards [eventually_ge_atTop (32^3 : ℕ)] with N hn
  intro A ha h hsize
  have hk : 32 ≤ A.card := by
    by_contra! he
    have := Nat.pow_le_pow_left (show A.card ≤ 31 by omega) 3
    omega
  have hr : N.sqrt.sqrt ≤ A.card := by
    have he : N ≤ A.card^4 := hsize.trans (Nat.pow_le_pow_right (by omega) (by decide))
    have h₁ := Nat.sqrt_le_sqrt he
    rw [show A.card^4 = (A.card^2)*(A.card^2) by ring, Nat.sqrt_eq] at h₁
    have h₂ := Nat.sqrt_le_sqrt h₁
    rwa [sq, Nat.sqrt_eq] at h₂
  have hL : 1 ≤ A.card * (Nat.sqrt A.card + 1) := by
    exact Nat.mul_pos (by omega) (by omega)
  refine (cyclic_gap_bound A N _ ha (fits_window N A ha h hk) h).trans
    (scale_error (by exact_mod_cast hL) (by unfold d; positivity) ?_)
  unfold d
  exact_mod_cast Nat.mul_le_mul_left A.card (Nat.add_le_add_right (Nat.sqrt_le_sqrt hr) 1)

/-- The signed support has weighted density at most one half near A.
Distinct integer lifts of a residue count separately. -/
def H2 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ => (1:ℝ)) ∧ (∀ N, 0 ≤ ε N) ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
    N ≤ A.card ^ 3 →
    let L := A.card * (Nat.sqrt A.card + 1)
    let W := fun z : ℤ => ∑ i ∈ range L, ∑ d ∈ A, ∑ j ∈ range L,
      if (z : ZMod N) + i = (d : ZMod N) + j then (1:ℝ) else 0
    let T := (A ×ˢ A ×ˢ A).filter fun t => t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
    let g := fun t : ℕ × ℕ × ℕ => (t.1:ℤ) + t.2.1 - t.2.2
    2 * (∑ z ∈ T.image g, W z) ≤ (1 + ε N) * A.card * (L:ℝ)^2

lemma cancel_window {k n L B C u v : ℝ} (hk : 0 < k) (hn : 0 ≤ n)
    (hl : 0 < L) (h : (k^2*L)^2 ≤ n * (2*B + 2*k*C))
    (hu : C ≤ u * L^2) (hv : 2*B ≤ (1+v)*k*L^2) :
    k^3 ≤ (1+u+u+v) * n := by
  apply (mul_le_mul_iff_left₀ (show 0 < k*L^2 by positivity)).mp
  have ht := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*k by positivity)
  have hs := mul_le_mul_of_nonneg_left (add_le_add hv ht) hn
  linarith only [h,hs]

lemma root_bound {k n q : ℝ} (hk : 0 ≤ k) (hn : 0 ≤ n) (hq : 0 ≤ q)
    (h : k^3 ≤ (1+q)*n) : k ≤ (1+q)*n^((1:ℝ)/3) := by
  have ht : 1 + q ≤ (1+q)^3 := by nlinarith [sq_nonneg q, pow_nonneg hq 3]
  have hp : 0 < 1+q := by linarith
  rw [mul_comm, ← div_le_iff₀ hp, one_div]
  apply (Real.le_rpow_inv_iff_of_pos (div_nonneg hk hp.le) hn (by norm_num : (0:ℝ) < 3)).mpr
  rw [Real.rpow_ofNat, div_pow, div_le_iff₀ (by positivity)]
  exact h.trans ((mul_le_mul_of_nonneg_right ht hn).trans_eq (mul_comm _ _))

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R1.H2 := by
  classical
  rintro ⟨u,hu,hup,hgap⟩ ⟨v,hv,hvp,hsupp⟩
  refine ⟨fun N => u N + u N + v N, (hu.add hu).add hv, ?_⟩
  filter_upwards [hgap,hsupp,eventually_gt_atTop 0] with N hg hs hn
  have hq : 0 ≤ u N + u N + v N := add_nonneg (add_nonneg (hup N) (hup N)) (hvp N)
  apply root_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq
  let B : ℝ := (1 + (u N + u N + v N)) * N
  have hB : (N:ℝ) ≤ B := le_mul_of_one_le_left (by positivity) (by linarith)
  have aux (A : Finset ℕ) (ha : A ⊆ Icc 1 N) (hb : (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v)) :
      (A.card:ℝ)^3 ≤ B := by
    by_cases hd : N ≤ A.card^3
    · have hpos : 0 < A.card := Nat.pos_of_ne_zero (by
        intro hz; rw [hz] at hd; simp at hd; omega)
      have hL : 0 < A.card * (Nat.sqrt A.card + 1) := by positivity
      have h := cancel_window (by exact_mod_cast hpos) (Nat.cast_nonneg N)
        (by exact_mod_cast hL) (window A N _ hn hb) (hg A ha hb hd) (hs A ha hb hd)
      unfold B
      linarith only [h]
    · exact le_trans (by exact_mod_cast (le_of_not_ge hd : A.card^3 ≤ N)) hB
  let S := (Icc 1 N).powerset.filter fun A => (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v)
  have hne : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro a b ha hb h _ _
    have : a = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => notMem_empty _ (h x hx))
    simp [this] at ha
  obtain ⟨A,hA,he⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  obtain ⟨ha,hb⟩ := mem_filter.mp hA
  change ((S.sup Finset.card : ℕ) : ℝ)^3 ≤ B
  rw [he]
  exact aux A (mem_powerset.mp ha) hb

end OMA.R_Erdos241_erdos_241_R1_H2_R3
