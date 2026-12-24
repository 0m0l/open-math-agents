import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2

namespace Green68Section
open Finset
variable {p : ℕ} [Fact p.Prime]

def tail3 (x : (Fin 4 → ZMod p)) : (Fin 3 → ZMod p) := fun i => x i.succ
def level (a : (Fin 3 → ZMod p)) (x : (Fin 4 → ZMod p)) : (ZMod p) := x 0 - ∑ i, a i * x i.succ
def size (A : Finset (Fin 4 → ZMod p)) (a : (Fin 3 → ZMod p)) (b : (ZMod p)) :=
  (A.filter fun x => level a x = b).card

theorem shift (a : (Fin 3 → ZMod p)) (x : (Fin 4 → ZMod p)) (i : Fin 3) (s : (ZMod p)) :
    level (fun j => a j + if i = j then s else 0) x =
    level a x - s * x i.succ := by
  simp [level, add_mul, sum_add_distrib, ite_mul, sub_sub]

theorem collision (x y : (Fin 4 → ZMod p)) (hne : x ≠ y) :
    (univ.filter fun a : (Fin 3 → ZMod p) => level a x = level a y).card ≤ p^2 := by
  classical
  let D := univ.filter fun a : (Fin 3 → ZMod p) => level a x = level a y
  by_cases h : ∀ i : Fin 3, x i.succ = y i.succ
  · have he : D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      apply hne
      have hh := (mem_filter.mp ha).2
      funext j
      refine Fin.cases ?_ (fun i => h i) j
      simpa [level, h] using hh
    change D.card ≤ _
    simp [he]
  replace h := not_forall.mp h
  obtain ⟨i, hi⟩ := h
  let f : (Fin 3 → ZMod p) × (ZMod p) → (Fin 3 → ZMod p) := fun z j => z.1 j + if i = j then z.2 else 0
  have bound : (D ×ˢ (univ : Finset (ZMod p))).card ≤ (univ : Finset (Fin 3 → ZMod p)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    rintro ⟨a,s⟩ ha ⟨b,t⟩ hb hab
    have eq1 := (mem_filter.mp (mem_product.mp ha).1).2
    have eq2 := (mem_filter.mp (mem_product.mp hb).1).2
    have eq3 := congrArg (fun c => level c x - level c y) hab
    simp only [f, shift, eq1, eq2] at eq3
    have st : s = t := by
      have z : (s-t)*(x i.succ-y i.succ) = 0 := by linear_combination -eq3
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hi))
    subst t
    have ab : a = b := by
      funext j
      exact add_right_cancel (congrFun hab j)
    rw [ab]
  simp only [card_product, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at bound
  exact le_of_mul_le_mul_right (show D.card*p ≤ p^2*p by simpa [pow_succ] using bound)
    (Fact.out : p.Prime).pos

theorem first (A : Finset (Fin 4 → ZMod p)) (a : (Fin 3 → ZMod p)) : ∑ b : (ZMod p), size A a b = A.card := by
  exact (card_eq_sum_card_fiberwise (f := level a) (t := univ) (s := A)
    (fun _ _ => mem_univ _)).symm

theorem second (A : Finset (Fin 4 → ZMod p)) :
    ∑ a : (Fin 3 → ZMod p), ∑ b : (ZMod p), size A a b ^ 2 ≤ A.card * (p^3 + A.card * p^2) := by
  classical
  have one (a : (Fin 3 → ZMod p)) : ∑ b : (ZMod p), size A a b ^ 2 = ∑ x ∈ A, size A a (level a x) := by
    rw [← sum_fiberwise_of_maps_to (g := level a) (t := univ) (s := A)
      (fun _ _ => mem_univ _) (fun x => size A a (level a x))]
    apply sum_congr rfl
    intro b _
    calc
      _ = ∑ _x ∈ A.filter (fun x => level a x = b), size A a b := by
        simp [size, sq]
      _ = _ := sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
  simp_rw [one]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => p^3 + A.card * p^2) ?_) (by simp)
  intro x hx
  simp only [size, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ A, ((if x = y then p^3 else 0) + p^2) := by
      apply sum_le_sum
      intro y hy
      by_cases e : x = y
      · subst y
        simp [ZMod.card]
      · rw [← card_filter, if_neg e, zero_add]; exact collision y x (Ne.symm e)
    _ = _ := by simp [sum_add_distrib, hx]

theorem pick (A : Finset (Fin 4 → ZMod p)) (small : A.card ≤ 2*p^2) :
    ∃ (a : (Fin 3 → ZMod p)) (b : (ZMod p)), A.card ≤ 2*p*size A a b ∧ size A a b ≤ 8*p := by
  have hp := (Fact.out : p.Prime).pos
  by_cases hz : A.card = 0
  · exact ⟨0,0,by simp [hz],by simp [size,card_eq_zero.mp hz]⟩
  by_contra! h
  have bad (a : (Fin 3 → ZMod p)) (b : (ZMod p)) : 8*p*size A a b ≤ 4*A.card + size A a b ^ 2 := by
    by_cases hy : A.card ≤ 2*p*size A a b
    · have hb := h a b hy
      exact le_trans (Nat.mul_le_mul_right _ hb.le) (by rw [sq]; omega)
    · nlinarith
  have allb (a : (Fin 3 → ZMod p)) := sum_le_sum (s := univ) (fun b _ => bad a b)
  have both := sum_le_sum (s := univ) (fun a _ => allb a)
  simp only [← mul_sum, first, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, smul_eq_mul] at both
  have aux := second A
  have pp : 0 < A.card*p^4 := Nat.mul_pos (Nat.pos_of_ne_zero hz) (pow_pos hp _)
  nlinarith only [both, aux, pp, Nat.mul_le_mul_left (A.card*p^3) (show 1 ≤ p from hp), Nat.mul_le_mul_left (A.card*p^2) small]

def liftLin (a : (Fin 3 → ZMod p)) : (Fin 3 → ZMod p) →ₗ[(ZMod p)] (Fin 4 → ZMod p) where
  toFun y := Fin.cons (∑ i, a i * y i) y
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [mul_add, sum_add_distrib]
    · simp
  map_smul' c y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [mul_sum, mul_left_comm]
    · simp

def graph (a : (Fin 3 → ZMod p)) (b : (ZMod p)) : (Fin 3 → ZMod p) →ᵃ[(ZMod p)] (Fin 4 → ZMod p) where
  toFun y := Fin.cons (b + ∑ i, a i * y i) y
  linear := liftLin a
  map_vadd' y v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftLin, mul_add, sum_add_distrib, add_left_comm]
    · simp [liftLin]

theorem graph_inj (a : (Fin 3 → ZMod p)) (b : (ZMod p)) : Function.Injective (graph a b) := by
  intro x y h
  funext i
  simpa [graph] using congrFun h i.succ

theorem in_graph (a : (Fin 3 → ZMod p)) (b : (ZMod p)) (x : (Fin 4 → ZMod p)) :
    graph a b (tail3 x) = x ↔ level a x = b := by
  constructor
  · intro e
    simpa [level, graph, tail3, sub_eq_iff_eq_add] using (congrFun e 0).symm
  · intro e
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [level, graph, tail3, sub_eq_iff_eq_add] using (sub_eq_iff_eq_add.mp e).symm
    · simp [graph, tail3]

theorem pullCap {A : Finset (Fin 4 → ZMod p)} {B : Finset (Fin 3 → ZMod p)} {φ : (Fin 3 → ZMod p) →ᵃ[(ZMod p)] (Fin 4 → ZMod p)}
    (hA : Green68.MeetsLinesInAtMost 2 A)
    (inj : Function.Injective φ) (mem : ∀ y ∈ B, φ y ∈ A) :
    Green68.MeetsLinesInAtMost 2 B := by
  intro s hs hc col
  apply hA (s.image φ) (image_subset_iff.mpr (fun y hy => mem y (hs hy)))
    ((card_image_of_injective _ inj).trans hc)
  obtain ⟨x,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨φ x,φ.linear v,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨t,rfl⟩ := h y hy
  exact ⟨t, by rw [AffineMap.map_vadd, map_smul]⟩

theorem parallel (A : Finset (Fin 4 → ZMod p)) (a : (Fin 3 → ZMod p)) : ∃ b : (ZMod p), A.card ≤ 2*p*size A a b := by
  obtain ⟨b,_,hb⟩ := exists_max_image (univ : Finset (ZMod p)) (size A a) univ_nonempty
  have t := sum_le_sum hb
  simp only [first, sum_const, card_univ, ZMod.card, smul_eq_mul] at t
  exact ⟨b, by nlinarith⟩

theorem small_section (A : Finset (Fin 4 → ZMod p)) (cap : Green68.MeetsLinesInAtMost 2 A)
    (small : A.card ≤ 2*p^2 ∨ A.card ≤ 8*p) :
    ∃ (B : Finset (Fin 3 → ZMod p)) (φ : (Fin 3 → ZMod p) →ᵃ[(ZMod p)] (Fin 4 → ZMod p)),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2*p*B.card ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ 8*p*B.card ^ 3 := by
  obtain ⟨a,b,lo,hi⟩ : ∃ (a : (Fin 3 → ZMod p)) (b : (ZMod p)), A.card ≤ 2*p*size A a b ∧ size A a b ≤ 8*p := by
    rcases small with h | h
    · exact pick A h
    obtain ⟨b,hb⟩ := parallel A 0
    exact ⟨0,b,hb,(card_filter_le A _).trans h⟩
  let S := A.filter fun x => level a x = b
  let B := S.image tail3
  have back (x) (hx : x ∈ S) := (in_graph a b x).mpr (mem_filter.mp hx).2
  have mem (y) : y ∈ B ↔ graph a b y ∈ A := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [back x hx]
      exact (mem_filter.mp hx).1
    · intro h
      have e : tail3 (graph a b y) = y := by ext i; simp [tail3,graph]
      exact mem_image.mpr ⟨graph a b y, mem_filter.mpr ⟨h,(in_graph a b _).mp
        (congrArg (graph a b) e)⟩,e⟩
  have cardB : B.card = size A a b := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact (back x hx).symm.trans ((congrArg (graph a b) he).trans (back y hy))
  refine ⟨B,graph a b,graph_inj a b,mem,pullCap cap (graph_inj a b)
    (fun y hy => (mem y).mp hy),by rwa [cardB],?_⟩
  intro F _ _
  exact le_trans (Nat.pow_le_pow_left (card_filter_le B _) 4)
    (by rw [show B.card^4 = B.card * B.card^3 by ring]; exact Nat.mul_le_mul_right _ (cardB.le.trans hi))

end Green68Section

namespace Green68Section
open Finset
variable {p : ℕ} [Fact p.Prime]

-- Young's inequality with a better constant for sections below half the mean.
theorem local_count (n y s m p : ℕ)
    (bad : n ≤ 2*p*y → 4*s ≤ m*p^4) :
    4*s*(8*p*n*y) ≤ 4*s*(4*p^2*y^2 + 3*n^2) + m*p^4*n^2 := by
  by_cases h : n ≤ 2*p*y
  · have z : 8*p*n*y ≤ 4*p^2*y^2 + 3*n^2 + n^2 := by
      have t := sq_nonneg ((p:ℤ)*y-n)
      apply Int.ofNat_le.mp
      push_cast
      nlinarith only [t]
    have r := Nat.mul_le_mul_left (4*s) z
    rw [mul_add] at r
    exact r.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (bad h)) _)
  · have z : 8*p*n*y ≤ 4*p^2*y^2 + 3*n^2 := by
      have t : (2:ℤ)*p*y ≤ n := by exact_mod_cast (le_of_not_ge h)
      apply Int.ofNat_le.mp
      push_cast
      nlinarith only [mul_nonneg (sub_nonneg.mpr t) (show (0:ℤ) ≤ 3*n-2*p*y by omega)]
    exact (Nat.mul_le_mul_left _ z).trans (Nat.le_add_right _ _)

theorem many_sections (A : Finset (Fin 4 → ZMod p)) (big : 8*p < A.card)
    (M : (Fin 3 → ZMod p) → (ZMod p) → ℕ) (S : ℕ) (hS : 0 < S)
    (hM : ∑ a : (Fin 3 → ZMod p), ∑ b : (ZMod p), M a b ≤ S) :
    ∃ (a : (Fin 3 → ZMod p)) (b : (ZMod p)), A.card ≤ 2*p*size A a b ∧ M a b * p^4 ≤ 4*S := by
  by_contra! h
  have each (a : (Fin 3 → ZMod p)) (b : (ZMod p)) :=
    local_count A.card (size A a b) S (M a b) p (fun e => (h a b e).le)
  have tot := sum_le_sum (s := univ) (fun a _ =>
    sum_le_sum (s := univ) (fun b _ => each a b))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, first, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, smul_eq_mul] at tot
  have hp := (Fact.out : p.Prime).pos
  have hn : 0 < A.card := by omega
  have h1 := Nat.mul_le_mul_left (16*S*p^2) (second A)
  have h2 := Nat.mul_le_mul_right (p^4*A.card^2) hM
  have h3 := Nat.mul_lt_mul_of_pos_left big
    (show 0 < 2*S*p^4*A.card by positivity)
  nlinarith only [tot,h1,h2,h3,show 0 < S*p^4*A.card^2 by positivity]

theorem fourth_transfer (n y s m p c : ℕ) (hp : 0 < p)
    (hn : n ≤ 2*p*y) (hm : m*p^4 ≤ 4*s) (hs : s^4 ≤ c*p^14*n^3) :
    m^4 ≤ 2048*c*p*y^3 := by
  apply le_of_mul_le_mul_right _ (show 0 < p^16 by positivity)
  calc
    m^4 * p^16 = (m*p^4)^4 := by ring
    _ ≤ (4*s)^4 := Nat.pow_le_pow_left hm _
    _ = 256 * s^4 := by ring
    _ ≤ 256 * (c*p^14*n^3) := Nat.mul_le_mul_left _ hs
    _ ≤ 256 * (c*p^14*(2*p*y)^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
    _ = 2048*c*p*y^3 * p^16 := by ring

-- The aggregate inequality is the geometric input still needed.
theorem section_from_average (A : Finset (Fin 4 → ZMod p)) (cap : Green68.MeetsLinesInAtMost 2 A)
    (big : 8*p < A.card) (M : (Fin 3 → ZMod p) → (ZMod p) → ℕ) (S C : ℕ) (hS : 0 < S)
    (hM : ∑ a : (Fin 3 → ZMod p), ∑ b : (ZMod p), M a b ≤ S) (bound : S^4 ≤ C*p^14*A.card^3)
    (major : ∀ (a : (Fin 3 → ZMod p)) (b : (ZMod p)) (F : MvPolynomial (Fin 3) (ZMod p)),
      F ≠ 0 → F.totalDegree ≤ 3 →
      (((A.filter fun x => level a x = b).image tail3).filter
        fun y => MvPolynomial.eval y F = 0).card ≤ M a b) :
    ∃ (B : Finset (Fin 3 → ZMod p)) (φ : (Fin 3 → ZMod p) →ᵃ[(ZMod p)] (Fin 4 → ZMod p)),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2*p*B.card ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ 2048*C*p*B.card ^ 3 := by
  obtain ⟨a,b,lo,hi⟩ := many_sections A big M S hS hM
  let slice := A.filter fun x => level a x = b
  let B := slice.image tail3
  have back (x) (hx : x ∈ slice) := (in_graph a b x).mpr (mem_filter.mp hx).2
  have mem (y) : y ∈ B ↔ graph a b y ∈ A := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [back x hx]
      exact (mem_filter.mp hx).1
    · intro h
      have e : tail3 (graph a b y) = y := by ext i; simp [tail3,graph]
      exact mem_image.mpr ⟨graph a b y, mem_filter.mpr ⟨h,(in_graph a b _).mp
        (congrArg (graph a b) e)⟩,e⟩
  have cardB : B.card = size A a b := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact (back x hx).symm.trans ((congrArg (graph a b) he).trans (back y hy))
  refine ⟨B,graph a b,graph_inj a b,mem,pullCap cap (graph_inj a b)
    (fun y hy => (mem y).mp hy),by rwa [cardB],?_⟩
  intro F hf hd
  rw [cardB]
  exact (Nat.pow_le_pow_left (major a b F hf hd) 4).trans
    (fourth_transfer _ _ _ _ _ _ (Fact.out : p.Prime).pos lo hi bound)

end Green68Section

namespace Green68Section
open Finset

theorem cs_ones {ι : Type*} (E : Finset ι) (x : ι → ℕ) :
    (∑ i ∈ E, x i)^2 ≤ E.card * ∑ i ∈ E, x i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℕ)) x

theorem two_sq (a b : ℕ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by
  apply Int.ofNat_le.mp
  push_cast
  nlinarith only [sq_nonneg ((a:ℤ)-b)]

-- The upper tail is sufficient. Subtract the mean before using Cauchy–Schwarz.
theorem exceptional_pairs {ι : Type*} (E : Finset ι) (x : ι → ℕ)
    (p n c : ℕ) (hp : 0 < p) (hn : n ≤ 2*p^3)
    (he : E.card^2 ≤ c*p^15)
    (hv : ∑ i ∈ E, (p^2*x i - n)^2 ≤ c*p^10*n) :
    (∑ i ∈ E, x i)^2 ≤ (4*c + 2*c^2)*p^14*n := by
  let d := fun i => p^2*x i - n
  have hmean : (E.card*n)^2 ≤ 2*c*p^18*n := by
    calc
      _ = E.card^2*n*n := by ring
      _ ≤ c*p^15*(2*p^3)*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul he hn)
      _ = _ := by ring
  have he' : E.card ≤ c*p^8 := by
    by_cases hz : c = 0
    · simp [hz] at he
      simp [he,hz]
    have t : c*p^15 ≤ (c*p^8)^2 := by
      calc
        _ ≤ c^2*p^16 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right hp (by decide))
        _ = _ := by ring
    by_contra! lt
    exact (not_lt_of_ge (he.trans t)) (Nat.pow_lt_pow_left lt (by decide))
  have htail : (∑ i ∈ E, d i)^2 ≤ c^2*p^18*n := by
    exact (cs_ones E d).trans ((Nat.mul_le_mul he' hv).trans (by apply le_of_eq; ring))
  have hsum : p^2*(∑ i ∈ E, x i) ≤ E.card*n + ∑ i ∈ E, d i := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    dsimp [d]
    omega
  apply le_of_mul_le_mul_left _ (show 0 < p^4 by positivity)
  calc
    _ = (p^2*(∑ i ∈ E, x i))^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hsum 2
    _ ≤ _ := two_sq _ _
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 2 hmean) (Nat.mul_le_mul_left 2 htail)
    _ = _ := by ring

theorem incidence_transfer (s n p c t : ℕ)
    (hn : p^2 ≤ n) (ht : t^2 ≤ (4*c+2*c^2)*p^14*n)
    (hs : s^2 ≤ c*n*(c*p^8+t)) :
    s^4 ≤ c^2*(6*c^2 + 8*c)*p^14*n^3 := by
  have a : (c*p^8)^2 ≤ c^2*p^14*n := by
    calc
      _ = c^2*p^14*p^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn
  calc
    _ = (s^2)^2 := by ring
    _ ≤ (c*n*(c*p^8+t))^2 := Nat.pow_le_pow_left hs 2
    _ = (c*n)^2*(c*p^8+t)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left ((c*n)^2) (two_sq _ _)
    _ ≤ _ := Nat.mul_le_mul_left ((c*n)^2)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 a) (Nat.mul_le_mul_left 2 ht))
    _ = _ := by ring
end Green68Section

namespace Green68Section
open Finset

-- The same four incidences can be counted from either side.
theorem energy {α β : Type*} (I : Finset α) (J : Finset β) (f : α → β → ℕ) :
    (∑ i ∈ I, ∑ j ∈ I, (∑ x ∈ J, f i x * f j x)^2) =
    ∑ x ∈ J, ∑ y ∈ J, (∑ i ∈ I, f i x * f i y)^2 := by
  simp only [sq, sum_mul_sum]
  -- Move the two inner sums past the two outer sums.
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable {p : ℕ} [Fact p.Prime]

def hit (i : ((Fin 3 → ZMod p) × ZMod p)) (x : (Fin 4 → ZMod p)) : ℕ := if level i.1 x = i.2 then 1 else 0
def common (A : Finset (Fin 4 → ZMod p)) (ij : ((Fin 3 → ZMod p) × ZMod p) × ((Fin 3 → ZMod p) × ZMod p)) :=
  ∑ x ∈ A, hit ij.1 x * hit ij.2 x

theorem hit_sum (x : (Fin 4 → ZMod p)) : ∑ i : ((Fin 3 → ZMod p) × ZMod p), hit i x = p^3 := by
  rw [Fintype.sum_prod_type]
  simp [hit, ZMod.card]

theorem common_sum (A : Finset (Fin 4 → ZMod p)) : ∑ ij : ((Fin 3 → ZMod p) × ZMod p) × ((Fin 3 → ZMod p) × ZMod p), common A ij = A.card*p^6 := by
  unfold common
  rw [sum_comm]
  simp only [Fintype.sum_prod_type (α₁ := ((Fin 3 → ZMod p) × ZMod p)) (α₂ := ((Fin 3 → ZMod p) × ZMod p)), sum_const, smul_eq_mul, ← mul_sum, ← sum_mul, hit_sum,
    show p^6 = p^3*p^3 by ring]

theorem joint (x y : (Fin 4 → ZMod p)) :
    (∑ i : ((Fin 3 → ZMod p) × ZMod p), hit i x * hit i y)^2 ≤ (if x = y then p^6 else 0) + p^4 := by
  have h : (∑ i : ((Fin 3 → ZMod p) × ZMod p), hit i x * hit i y) =
      (univ.filter fun a : (Fin 3 → ZMod p) => level a x = level a y).card := by
    rw [Fintype.sum_prod_type, card_filter]
    apply sum_congr rfl
    intro a _
    simp [hit, eq_comm]
  rw [h]
  by_cases e : x = y
  · subst y
    simp [ZMod.card, ← pow_mul]
  · simpa [e, ← pow_mul] using Nat.pow_le_pow_left (collision x y e) 2

theorem common_sq (A : Finset (Fin 4 → ZMod p)) :
    ∑ ij : ((Fin 3 → ZMod p) × ZMod p) × ((Fin 3 → ZMod p) × ZMod p), common A ij ^ 2 ≤ A.card*(p^6 + A.card*p^4) := by
  unfold common
  rw [Fintype.sum_prod_type, energy univ A hit]
  refine le_trans (sum_le_sum (g := fun _ => p^6 + A.card*p^4) ?_) (by simp)
  intro x hx
  exact (sum_le_sum (s := A) (fun y _ => joint x y)).trans
    (by simp [sum_add_distrib, hx])

theorem excess (r n : ℕ) : (r-n)^2 + 2*n*r ≤ r^2 + n^2 := by
  by_cases h : n ≤ r
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    exact le_of_eq (by ring)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    apply Int.ofNat_le.mp
    push_cast
    nlinarith only [sq_nonneg ((r:ℤ)-n)]

theorem variance (A : Finset (Fin 4 → ZMod p)) (E : Finset (((Fin 3 → ZMod p) × ZMod p) × ((Fin 3 → ZMod p) × ZMod p))) :
    ∑ ij ∈ E, (p^2*common A ij - A.card)^2 ≤ p^10*A.card := by
  have h := sum_le_sum (s := univ) (fun ij _ => excess (p^2*common A ij) A.card)
  have hc : (univ : Finset (((Fin 3 → ZMod p) × ZMod p) × ((Fin 3 → ZMod p) × ZMod p))).card = p^8 := by
    simp [ZMod.card]
    ring
  simp only [sum_add_distrib, ← mul_sum, common_sum, mul_pow, sum_const, hc,
    smul_eq_mul] at h
  refine le_trans (sum_le_sum_of_subset (subset_univ E)) ?_
  nlinarith only [h, Nat.mul_le_mul_left (p^4) (common_sq A)]
end Green68Section

namespace Green68Section
open Finset
variable {p : ℕ} [Fact p.Prime]

def Sparse (A : Finset (Fin 4 → ZMod p)) :=
  ∀ G : MvPolynomial (Fin 4) (ZMod p), G ≠ 0 → G.totalDegree ≤ 3 →
    (A.filter fun y => MvPolynomial.eval y G = 0).card ^ 2 ≤ p ^ 2 * A.card

-- Only required on the large range. E may include the diagonal.
def PairEstimate (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → Sparse A → 2*p^2 < A.card → 8*p < A.card →
    ∃ (M : (Fin 3 → ZMod p) → ZMod p → ℕ) (E : Finset
      (((Fin 3 → ZMod p) × ZMod p) × ((Fin 3 → ZMod p) × ZMod p))),
      (∀ a b (F : MvPolynomial (Fin 3) (ZMod p)), F ≠ 0 → F.totalDegree ≤ 3 →
        (((A.filter fun x => level a x = b).image tail3).filter
          fun y => MvPolynomial.eval y F = 0).card ≤ M a b) ∧
      E.card^2 ≤ c*p^15 ∧
      (1 + ∑ a, ∑ b, M a b)^2 ≤ c*A.card*(c*p^8 + ∑ ij ∈ E, common A ij)

theorem cap_size (A : Finset (Fin 4 → ZMod p)) (cap : Green68.MeetsLinesInAtMost 2 A) :
    A.card ≤ 2*p^3 := by
  let f := fun y : (Fin 3 → ZMod p) => A.filter fun x => tail3 x = y
  have h (y : (Fin 3 → ZMod p)) : (f y).card ≤ 2 := by
    by_contra! he
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (show 3 ≤ (f y).card from he)
    apply cap s (hs.trans (filter_subset _ _)) hc
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      ⟨graph 0 0 y,fun j => if j = 0 then 1 else 0,?_⟩
    intro x hx
    refine ⟨x 0,?_⟩
    have e : tail3 x = y := (mem_filter.mp (hs hx)).2
    subst y
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [graph]
    · simp [graph,tail3]
  have t := sum_le_sum (s := univ) (fun y _ => h y)
  have eq := card_eq_sum_card_fiberwise (f := tail3) (t := univ) (s := A)
    (fun _ _ => mem_univ _)
  exact eq.trans_le (t.trans (by simp [ZMod.card,mul_comm]))

theorem h2_of_pairs (c : ℕ) (hc : 1 ≤ c) (pairs : PairEstimate c) :
  ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∀ A : Finset (Fin 4 → ZMod p),
    Green68.MeetsLinesInAtMost 2 A →
    (∀ G : MvPolynomial (Fin 4) (ZMod p), G ≠ 0 → G.totalDegree ≤ 3 →
      (A.filter fun y => MvPolynomial.eval y G = 0).card ^ 2 ≤ p ^ 2 * A.card) →
    ∃ (B : Finset (Fin 3 → ZMod p)) (φ : (Fin 3 → ZMod p) →ᵃ[ZMod p] (Fin 4 → ZMod p)),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2 * p * B.card ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3 := by
  let C := c^2*(6*c^2 + 8*c)
  have posC : 0 < C := by unfold C; positivity
  refine ⟨2048*C,?_⟩
  intro p inst A cap sparse
  by_cases small : A.card ≤ 2*p^2 ∨ A.card ≤ 8*p
  · obtain ⟨B,φ,inj,mem,cb,lo,hi⟩ := small_section A cap small
    refine ⟨B,φ,inj,mem,cb,lo,?_⟩
    intro F hf hd
    exact (hi F hf hd).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 8 ≤ 2048*C by unfold C; omega)))
  push Not at small
  obtain ⟨M,E,major,he,hs⟩ := pairs p A cap sparse small.1 small.2
  have hv := (variance A E).trans (show p^10*A.card ≤ c*p^10*A.card by
    simpa using Nat.mul_le_mul_right (p^10*A.card) hc |>.trans (le_of_eq (mul_assoc c _ _).symm))
  have ht := exceptional_pairs E (common A) p A.card c (Fact.out : p.Prime).pos
    (cap_size A cap) he hv
  have avg := incidence_transfer _ _ _ _ _ (by have := small.1; omega) ht hs
  exact section_from_average A cap small.2 M _ C (Nat.succ_pos _ |>.trans_le
    (le_of_eq (Nat.add_comm _ 1))) (Nat.le_add_left _ 1) avg major

end Green68Section

namespace Green68Section
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem rich_sections (D : Finset (Fin 4 → ZMod p)) (n : ℕ) (hn : p^2 ≤ n)
    (hd : D.card^2 ≤ p^2*n) :
    (univ.filter fun i : ((Fin 3 → ZMod p) × ZMod p) => 4*n ≤ size D i.1 i.2 ^ 2).card ≤ p^3 := by
  have hp := (Fact.out : p.Prime).pos
  have hdn : D.card ≤ n := by
    by_contra! e
    exact (not_lt_of_ge (hd.trans (Nat.mul_le_mul_right n hn)))
      (by simpa [sq] using Nat.pow_lt_pow_left e (show 2 ≠ 0 by decide))
  have each (y : ℕ) :
      (if 4*n ≤ y^2 then 1 else 0)*(p^2*n) + 2*D.card*(p*y) ≤
        p^2*y^2 + D.card^2 := by
    split
    · next h =>
        have h1 := Nat.mul_le_mul_left (p^2) h
        have h2 : 2*D.card ≤ p*y := by
          by_contra! e
          nlinarith only [hd,h1,Nat.pow_lt_pow_left e (show 2 ≠ 0 by decide)]
        apply Int.ofNat_le.mp
        have h4 : 2*(D.card:ℤ) ≤ p*y := by exact_mod_cast h2
        have h5 : (p:ℤ)^2*(4*n) ≤ (p:ℤ)^2*y^2 := by exact_mod_cast h1
        push_cast
        nlinarith only [h5, mul_nonneg (sub_nonneg.mpr h4)
          (show (0:ℤ) ≤ 3*(p*y)-2*D.card by omega)]
    · apply Int.ofNat_le.mp
      push_cast
      nlinarith only [sq_nonneg ((p:ℤ)*y-D.card)]
  have h := sum_le_sum (s := univ) (fun (a : (Fin 3 → ZMod p)) _ =>
    sum_le_sum (s := univ) (fun (b : (ZMod p)) _ => each (size D a b)))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, first, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, smul_eq_mul] at h
  rw [card_filter, Fintype.sum_prod_type]
  apply le_of_mul_le_mul_right _ (show 0 < p^2*n from Nat.mul_pos
    (pow_pos hp _) (lt_of_lt_of_le (pow_pos hp _) hn))
  nlinarith only [h, Nat.mul_le_mul_left (p^2) (second D),
    Nat.mul_le_mul_left (p^5) hdn]

theorem sparse_rich (A : Finset (Fin 4 → ZMod p)) (hs : Sparse A) (hn : p^2 ≤ A.card)
    (G : MvPolynomial (Fin 4) (ZMod p)) (hg : G ≠ 0) (hdeg : G.totalDegree ≤ 3) :
    (univ.filter fun i : ((Fin 3 → ZMod p) × ZMod p) => 4*A.card ≤
      size (A.filter fun y => MvPolynomial.eval y G = 0) i.1 i.2 ^ 2).card ≤ p^3 :=
  rich_sections _ _ hn (hs G hg hdeg)
end Green68Section

namespace Green68Sprint
open Finset
variable {α : Type*}

theorem shrink (s : Finset α) (miss : α → ℕ) (B : ℕ)
    (pool : ℕ → Finset α → Prop)
    (last : ∀ u, pool 0 u → u.card ≤ B)
    (step : ∀ t u, pool (t+1) u → ∀ x ∈ u, ∃ v ⊆ u,
       pool t v ∧ u.card ≤ v.card + B + miss x)
    (t : ℕ) (hs : pool t s) :
    s.card ^ 2 ≤ 16^t * (B^2 + 2 * ∑ x ∈ s, miss x) := by
  induction t generalizing s with
  | zero =>
    simp only [pow_zero, one_mul]
    exact (Nat.pow_le_pow_left (last s hs) 2).trans (Nat.le_add_right _ _)
  | succ t ih =>
    have hpow : 1 ≤ 16^t := Nat.one_le_pow _ _ (by decide)
    by_cases h : ∀ x ∈ s, s.card ≤ 2 * miss x
    · have hh := sum_le_sum h
      rw [sum_const, smul_eq_mul, ← mul_sum, ← sq] at hh
      exact hh.trans ((Nat.le_add_left _ (B^2)).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
    push Not at h
    obtain ⟨x,hx,low⟩ := h
    obtain ⟨v,sub,ok,loss⟩ := step t s hs x hx
    have hv := ih v ok
    have hm : ∑ x ∈ v, miss x ≤ ∑ x ∈ s, miss x :=
      sum_le_sum_of_subset sub
    rw [pow_succ 16 t]
    have ht : v.card^2 ≤ 16^t * (B^2 + 2 * ∑ x ∈ s, miss x) :=
      hv.trans (Nat.mul_le_mul_left _ (by omega))
    have hb : B^2 ≤ 16^t * (B^2 + 2 * ∑ x ∈ s, miss x) :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hpow)
    have disj : s.card ≤ 4*v.card ∨ s.card ≤ 4*B := by omega
    rcases disj with he | he
    · nlinarith only [Nat.pow_le_pow_left he 2,ht]
    · nlinarith only [Nat.pow_le_pow_left he 2,hb]

end Green68Sprint

namespace Green68Sprint
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def missing (N : α → Finset α) (i x : α) := ((N i) \ (N x)).card

def wedges (N : α → Finset α) (x y : α) :=
  (univ.filter fun i => x ∈ N i ∧ y ∈ N i ∧ y ∉ N x).card

theorem count_wedges (N : α → Finset α) :
    ∑ i, ∑ x ∈ N i, missing N i x = ∑ x, ∑ y, wedges N x y := by
  unfold wedges
  simp only [card_filter]
  conv_rhs =>
    arg 2; ext x; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter_of_ne (s := univ) (p := fun x => x ∈ N i)
     (f := fun x => ∑ y, if x ∈ N i ∧ y ∈ N i ∧ y ∉ N x then (1:ℕ) else 0)
     (by intro x _ h; by_contra e; simp [e] at h)]
  rw [filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl
  intro x hx
  simp [missing, hx, show (N i \ N x) =
    univ.filter (fun y => y ∈ N i ∧ y ∉ N x) by ext; simp]
end Green68Sprint

namespace Green68Sprint
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem wedge_bound (N : α → Finset α) (p c : ℕ) (hα : Fintype.card α = p^4)
    (bad : α → Finset α) (few : (∑ x, (bad x).card) ≤ c*p^7)
    (good : ∀ x y, y ∉ bad x → wedges N x y ≤ c*p^3) :
    ∑ i, ∑ x ∈ N i, missing N i x ≤ 2*c*p^11 := by
  rw [count_wedges]
  have h (x y : α) : wedges N x y ≤ c*p^3 + (if y ∈ bad x then 1 else 0)*p^4 := by
    by_cases e : y ∈ bad x
    · have t : wedges N x y ≤ p^4 := (card_filter_le _ _).trans (by simp [hα])
      simp only [if_pos e, one_mul]
      exact t.trans (Nat.le_add_left _ _)
    · simpa [e] using good x y e
  have t := sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun y _ => h x y))
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, hα,
      ← sum_mul, ← card_filter, filter_mem_eq_inter, univ_inter] at t
  nlinarith only [t, Nat.mul_le_mul_right (p^4) few]

end Green68Sprint

namespace Green68Sprint
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem compatible_edges (N : α → Finset α) (p c : ℕ) (hp : 1 ≤ p)
    (hα : Fintype.card α = p^4)
    (bad : α → Finset α) (few : (∑ x, (bad x).card) ≤ c*p^7)
    (good : ∀ x y, y ∉ bad x → wedges N x y ≤ c*p^3)
    (pool : α → ℕ → Finset α → Prop)
    (start : ∀ i, pool i 4 (N i))
    (last : ∀ i u, pool i 0 u → u.card ≤ c*p^3)
    (step : ∀ i t u, pool i (t+1) u → ∀ x ∈ u, ∃ v ⊆ u,
       pool i t v ∧ u.card ≤ v.card + c*p^3 + missing N i x) :
    (∑ i, (N i).card)^2 ≤ 16^4*(c^2+4*c)*p^15 := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    shrink (N i) (missing N i) (c*p^3) (pool i) (last i) (step i) 4 (start i))
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, hα] at h
  have w := wedge_bound N p c hα bad few good
  have h1 : ∑ i, (N i).card^2 ≤ 16^4*(c^2+4*c)*p^11 := by
    nlinarith only [h, w, Nat.mul_le_mul_left (c^2*p^10) hp]
  have h2 := Green68Section.cs_ones univ (fun i => (N i).card)
  rw [card_univ,hα] at h2
  exact h2.trans ((Nat.mul_le_mul_left _ h1).trans (le_of_eq (by ring)))
end Green68Sprint

namespace Green68Sprint
open Finset
variable {α R : Type*} [CommRing R]

theorem product_difference (s : Finset α) (L : α → R) (x y : R) :
    x-y ∣ (∏ j ∈ s, (x-L j)) - ∏ j ∈ s, (y-L j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    obtain ⟨q,hq⟩ := ih
    refine ⟨(∏ j ∈ s, (y-L j)) + (x-L a)*q,?_⟩
    rw [sub_eq_iff_eq_add.mp hq]
    ring

-- Newton sums of bounded weighted degree, with a free last coordinate.
inductive Newton (L : α → R) (deg : R → ℕ) (d : ℕ) : (R → R) → Prop
  | zero : Newton L deg d (fun _ => 0)
  | addTerm {P : R → R} (h : Newton L deg d P) (s : Finset α) (q : R)
      (bound : s.card + deg q ≤ d) :
      Newton L deg d (fun x => P x + (∏ j ∈ s, (x-L j))*q)

theorem congruent {L : α → R} {deg : R → ℕ} {d : ℕ} {P : R → R}
    (h : Newton L deg d P) (x y : R) : x-y ∣ P x - P y := by
  induction h with
  | zero => simp
  | addTerm h s q bound ih =>
    rw [add_sub_add_comm, ← sub_mul]
    exact dvd_add ih (dvd_mul_of_dvd_left (product_difference s L x y) q)

theorem interpolate [DecompositionMonoid R] (L F : α → R) (deg : R → ℕ) (d : ℕ)
    (hdeg : ∀ i, deg (F i) ≤ d)
    (diff : ∀ x y, deg (x-y) ≤ max (deg x) (deg y))
    (eval : ∀ P, Newton L deg d P → ∀ i, deg (P (L i)) ≤ d)
    (exactDeg : ∀ (s : Finset α) i, i ∉ s → ∀ q : R, q ≠ 0 →
      s.card + deg q ≤ deg ((∏ j ∈ s, (L i-L j))*q))
    (indep : ∀ (s : Finset α) i, i ∉ s →
      (s : Set α).Pairwise (Function.onFun IsRelPrime (fun j => L i-L j)))
    (s : Finset α) (matchF : ∀ i ∈ s, ∀ j ∈ s, L i-L j ∣ F i-F j) :
    ∃ P, Newton L deg d P ∧ ∀ i ∈ s, P (L i) = F i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Newton.zero,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,hP,agree⟩ := ih (fun a ha b hb =>
      matchF a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    by_cases e : P (L i) = F i
    · exact ⟨P,hP,by intro j hj; rcases mem_insert.mp hj with rfl|h; exact e; exact agree j h⟩
    have div : (∏ j ∈ s, (L i-L j)) ∣ F i-P (L i) := by
      apply prod_dvd_of_isRelPrime (indep s i hi)
      intro j hj
      have t := congruent hP (L i) (L j)
      rw [agree j hj] at t
      have b := dvd_sub (matchF i (mem_insert_self _ _) j (mem_insert_of_mem hj)) t
      simpa only [sub_sub_sub_cancel_right] using b
    obtain ⟨q,hq⟩ := div
    have nz : q ≠ 0 := by
      intro h
      rw [h,mul_zero] at hq
      exact e (sub_eq_zero.mp hq).symm
    have bd := exactDeg s i hi q nz
    rw [← hq] at bd
    refine ⟨_,Newton.addTerm hP s q (bd.trans ((diff _ _).trans
      (max_le (hdeg i) (eval _ hP i)))),?_⟩
    simp only [Finset.mem_insert, forall_eq_or_imp]
    constructor
    · rw [← hq];ring
    · intro j hj
      have z : (∏ a ∈ s, (L j-L a)) = 0 :=
        prod_eq_zero hj (sub_self _)
      rw [z,zero_mul,add_zero,agree j hj]
end Green68Sprint

namespace Green68Sprint
open Finset
variable {α R : Type*} [CommRing R] [DecompositionMonoid R]
theorem propagate (L F : α → R) (deg : R → ℕ) (d : ℕ)
    (P : R → R) (hP : Newton L deg d P)
    (s : Finset α) (large : d < s.card) (agree : ∀ j ∈ s, P (L j) = F j)
    (i : α) (hd : deg (F i-P (L i)) ≤ d)
    (exactDeg : ∀ q : R, q ≠ 0 →
      s.card + deg q ≤ deg ((∏ j ∈ s, (L i-L j))*q))
    (indep : (s : Set α).Pairwise (Function.onFun IsRelPrime (fun j => L i-L j)))
    (matchF : ∀ j ∈ s, L i-L j ∣ F i-F j) :
    P (L i) = F i := by
  have div : (∏ j ∈ s, (L i-L j)) ∣ F i-P (L i) := by
    apply prod_dvd_of_isRelPrime indep
    intro j hj
    have t := congruent hP (L i) (L j)
    rw [agree j hj] at t
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (matchF j hj) t
  obtain ⟨q,hq⟩ := div
  by_cases hz : q = 0
  · rw [hz,mul_zero] at hq
    exact (sub_eq_zero.mp hq).symm
  have h := exactDeg q hz
  rw [← hq] at h
  omega
end Green68Sprint

namespace Green68Sprint
variable {α R S : Type*} [CommRing R] [CommRing S] [IsDomain S]

-- On a triple overlap, the two normalizations must coincide.
theorem scale_overlap (L F : α → R) (i j : α) (a b u v : R)
    (pair : L i - L j ∣ a*F i - b*F j)
    (tr : R →+* S) (equalL : tr (L i) = tr (L j))
    (root : tr (u*F i) = tr (v*F j))
    (nz : tr (F j) ≠ 0)
    (faithful : tr (u*b) = tr (v*a) → u*b = v*a)
    (unitA : IsUnit a) :
    L i - L j ∣ u*F i - v*F j := by
  have z := map_dvd tr pair
  rw [map_sub, equalL, sub_self, zero_dvd_iff, map_sub, sub_eq_zero] at z
  have eq : u*b = v*a := by
    apply faithful
    apply mul_right_cancel₀ nz
    rw [map_mul, map_mul, mul_assoc, mul_assoc, ← map_mul, ← z]
    rw [map_mul, map_mul] at root
    rw [map_mul]
    linear_combination tr a * root
  have t := dvd_mul_of_dvd_right pair u
  have w : u * (a * F i - b * F j) = a * (u * F i - v * F j) := by
    linear_combination - F j * eq
  rw [w] at t
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp unitA
  have q := dvd_mul_of_dvd_left t r
  rwa [mul_right_comm, hr, one_mul] at q
end Green68Sprint

namespace Green68Sprint
open Finset
variable {α R : Type*} [CommRing R]

theorem newton_degree (L : α → R) (deg : R → ℕ) (d : ℕ)
    (zero : deg 0 = 0) (one : deg 1 = 0)
    (add : ∀ x y, deg (x+y) ≤ max (deg x) (deg y))
    (mul : ∀ x y, deg (x*y) ≤ deg x + deg y)
    (x : R) (lin : ∀ j, deg (x-L j) ≤ 1)
    (P : R → R) (h : Newton L deg d P) : deg (P x) ≤ d := by
  classical
  have prodDeg (s : Finset α) : deg (∏ j ∈ s, (x-L j)) ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp [one]
    | @insert j s hj ih =>
      rw [prod_insert hj,card_insert_of_notMem hj]
      exact (mul _ _).trans ((Nat.add_le_add (lin j) ih).trans (le_of_eq (Nat.add_comm _ _)))
  induction h with
  | zero => simp [zero]
  | addTerm h s q bound ih =>
    exact (add _ _).trans (max_le ih ((mul _ _).trans
      ((Nat.add_le_add_right (prodDeg s) _).trans bound)))
end Green68Sprint

namespace Green68Sprint
open Finset
variable {α R : Type*} [CommRing R] [IsDomain R]
theorem exact_degree (L : α → R) (deg : R → ℕ)
    (mul : ∀ x y : R, x ≠ 0 → y ≠ 0 → deg (x*y) = deg x + deg y)
    (s : Finset α) (x : R) (lin : ∀ j ∈ s, x-L j ≠ 0 ∧ deg (x-L j) = 1)
    (q : R) (nz : q ≠ 0) :
    s.card + deg q ≤ deg ((∏ j ∈ s, (x-L j))*q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have a := lin j (mem_insert_self _ _)
    have b := fun i (hi : i ∈ s) => lin i (mem_insert_of_mem hi)
    have c : (∏ i ∈ s, (x-L i))*q ≠ 0 :=
      mul_ne_zero (prod_ne_zero_iff.mpr (fun i hi => (b i hi).1)) nz
    rw [card_insert_of_notMem hj,prod_insert hj,mul_assoc,mul _ _ a.1 c,a.2]
    have := ih b
    omega
end Green68Sprint

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]
abbrev Point (p : ℕ) := Fin 3 → ZMod p
abbrev Index (p : ℕ) := Point p × ZMod p
abbrev Three (p : ℕ) := MvPolynomial (Fin 3) (ZMod p)
abbrev Four (p : ℕ) := MvPolynomial (Fin 4) (ZMod p)

noncomputable def height (i : Index p) : Three p := C i.2 + ∑ j, C (i.1 j) * X j

theorem height_deg (i : Index p) : (height i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) (totalDegree_finsetSum_le ?_)
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

theorem height_eval (i : Index p) (x : Fin 4 → ZMod p) :
    eval (tail3 x) (height i) = x 0 ↔ level i.1 x = i.2 := by
  simp [height, tail3, level, sub_eq_iff_eq_add]
  exact eq_comm

noncomputable def restrictTo (L : Three p) : Four p →+* Three p :=
  eval₂Hom C (Fin.cons L (fun j : Fin 3 => X j))

theorem restrict_rename (L F : Three p) :
    restrictTo L (rename Fin.succ F) = F := by
  have h : (restrictTo L).comp (rename Fin.succ).toRingHom = RingHom.id (Three p) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [restrictTo]
    · intro j; simp [restrictTo]
  exact DFunLike.congr_fun h F

theorem restrict_zero (L : Three p) : restrictTo L (X 0) = L := by simp [restrictTo]

theorem specialize (L : Three p) (G : Four p) (x : Fin 4 → ZMod p)
    (hx : eval (tail3 x) L = x 0) :
    eval (tail3 x) (restrictTo L G) = eval x G := by
  have e : (eval (tail3 x)).comp (restrictTo L) = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [restrictTo]
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [restrictTo,hx]
      · simp [restrictTo,tail3]
  exact DFunLike.congr_fun e G

theorem ambient {d : ℕ} {P : Three p → Three p}
    (h : Newton height totalDegree d P) :
    ∃ G : Four p, G.totalDegree ≤ d ∧ ∀ L : Three p, restrictTo L G = P L := by
  induction h with
  | zero => exact ⟨0,by simp,by simp⟩
  | addTerm h s q bd ih =>
    obtain ⟨G,hG,eq⟩ := ih
    let D : Index p → Four p := fun j => X 0 - rename Fin.succ (height j)
    have hd (j) : (D j).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp)
        ((totalDegree_rename_le _ _).trans (height_deg j)))
    have prodBound : (∏ j ∈ s, D j).totalDegree ≤ s.card := by
      refine (totalDegree_finsetProd s D).trans ?_
      simpa using sum_le_sum (s := s) (fun j _ => hd j)
    refine ⟨G + (∏ j ∈ s, D j) * rename Fin.succ q,?_,?_⟩
    · exact (totalDegree_add _ _).trans (max_le hG ((totalDegree_mul _ _).trans
        ((Nat.add_le_add prodBound (totalDegree_rename_le _ _)).trans bd)))
    · intro L
      simp only [map_add,map_mul,map_prod,D,map_sub,restrict_rename,eq]
      simp [restrictTo]
end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

def Rich (A : Finset (Fin 4 → ZMod p)) (i : Index p) (F : Three p) : Prop :=
  4*A.card ≤ ((A.filter fun x => level i.1 x = i.2 ∧ eval (tail3 x) F = 0).card)^2

theorem few_extensions (A : Finset (Fin 4 → ZMod p))
    (hs : Sparse A) (hn : p^2 ≤ A.card) (d : ℕ) (hd : d ≤ 3)
    (P : Three p → Three p) (hP : Newton height totalDegree d P)
    (T : Finset (Index p))
    (ht : ∀ i ∈ T, P (height i) ≠ 0 ∧ Rich A i (P (height i))) :
    T.card ≤ p^3 := by
  obtain ⟨G,deg,eq⟩ := ambient hP
  rcases T.eq_empty_or_nonempty with e | ⟨j,hj⟩
  · simp [e]
  have nz : G ≠ 0 := by
    intro e
    apply (ht j hj).1
    rw [← eq,e,map_zero]
  refine (card_le_card ?_).trans (sparse_rich A hs hn G nz (deg.trans hd))
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,(ht i hi).2.trans (Nat.pow_le_pow_left (card_le_card ?_) 2)⟩
  intro x hx
  obtain ⟨ha,hx,hf⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨ha,?_⟩,hx⟩
  rw [← specialize (height i) G x ((height_eval i x).mpr hx),eq]
  exact hf
end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

theorem height_diff (i j : Index p) (h : i.1 ≠ j.1) :
    height i - height j ≠ 0 ∧ (height i-height j).totalDegree = 1 := by
  have low : (height i-height j).totalDegree ≠ 0 := by
    intro hz
    have e := totalDegree_eq_zero_iff_eq_C.mp hz
    apply h
    funext a
    have h0 := congrArg (eval (0 : Point p)) e
    have ha := congrArg (eval (fun b => if a = b then (1 : ZMod p) else 0)) e
    simp [height] at h0
    simp [height, mul_ite] at ha
    linear_combination ha - h0
  have hi := (totalDegree_sub (height i) (height j)).trans
    (max_le (height_deg i) (height_deg j))
  exact ⟨fun e => low (by rw [e,totalDegree_zero]),by omega⟩

theorem newton_eval (d : ℕ) (P : Three p → Three p)
    (hp : Newton height totalDegree d P) (i : Index p) :
    (P (height i)).totalDegree ≤ d :=
  newton_degree height totalDegree d totalDegree_zero totalDegree_one
    totalDegree_add totalDegree_mul (height i) (fun j =>
      (totalDegree_sub _ _).trans (max_le (height_deg i) (height_deg j))) P hp

end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

theorem height_inj : Function.Injective (height (p := p)) := by
  intro i j e
  have h : i.1 = j.1 := by
    by_contra ne
    exact (height_diff i j ne).1 (sub_eq_zero.mpr e)
  have h0 := congrArg (eval (0 : Point p)) e
  simp [height] at h0
  exact Prod.ext h h0

theorem parallel_count (i : Index p) :
    (univ.filter fun j : Index p => j.1 = i.1).card ≤ p := by
  refine le_trans (b := (univ : Finset (ZMod p)).card) ?_ (by simp [ZMod.card])
  apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
  exact fun _ ha _ hb he => Prod.ext
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

open Classical in
theorem pencil_count (i j : Index p) :
    (univ.filter fun x : Index p => ∃ r : ZMod p,
      height i - height x = C r * (height i - height j)).card ≤ p := by
  let S := (univ : Finset (ZMod p)).image (fun r => height i - C r * (height i - height j))
  refine le_trans (b := S.card) ?_ (card_image_le.trans (by simp [ZMod.card]))
  apply card_le_card_of_injOn height _ height_inj.injOn
  intro x hx
  obtain ⟨r,hr⟩ := (mem_filter.mp hx).2
  exact mem_image.mpr ⟨r,mem_univ _,by rw [← hr];ring⟩
end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

theorem const_unit (f : Three p) (nz : f ≠ 0) (hd : f.totalDegree = 0) : IsUnit f := by
  have e := totalDegree_eq_zero_iff_eq_C.mp hd
  have h : f.coeff 0 ≠ 0 := by
    intro t
    rw [t,map_zero] at e
    exact nz e
  exact e.symm ▸ (isUnit_iff_ne_zero.mpr h).map (C : ZMod p →+* Three p)

theorem linear_relprime (f g : Three p) (fnz : f ≠ 0) (gnz : g ≠ 0)
    (fd : f.totalDegree ≤ 1) (gd : g.totalDegree ≤ 1)
    (ne : ∀ r : ZMod p, f ≠ C r * g) : IsRelPrime f g := by
  intro q hq tq
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := tq
  have qnz : q ≠ 0 := by intro e; apply fnz; rw [ha,e,zero_mul]
  have anz : a ≠ 0 := by intro e; apply fnz; rw [ha,e,mul_zero]
  have bnz : b ≠ 0 := by intro e; apply gnz; rw [hb,e,mul_zero]
  by_cases h : q.totalDegree = 0
  · exact const_unit q qnz h
  rw [ha,totalDegree_mul_of_isDomain qnz anz] at fd
  rw [hb,totalDegree_mul_of_isDomain qnz bnz] at gd
  have ea := totalDegree_eq_zero_iff_eq_C.mp (show a.totalDegree = 0 by omega)
  have eb := totalDegree_eq_zero_iff_eq_C.mp (show b.totalDegree = 0 by omega)
  have t : b.coeff 0 ≠ 0 := by intro e; rw [e,map_zero] at eb; exact bnz eb
  exfalso
  apply ne (a.coeff 0 / b.coeff 0)
  calc
    f = q * C (a.coeff 0) := by rw [← ea,ha]
    _ = C (a.coeff 0 / b.coeff 0) * (q * C (b.coeff 0)) := by
      rw [mul_left_comm, ← map_mul,div_mul_cancel₀ _ t]
    _ = _ := by rw [← eb,← hb]

end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

def Regular (i : Index p) (s : Finset (Index p)) : Prop :=
  (∀ j ∈ s, i.1 ≠ j.1) ∧
  ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ r : ZMod p,
    height i-height j ≠ C r * (height i-height k)

theorem independent (i : Index p) (s : Finset (Index p)) (h : Regular i s) :
    (s : Set (Index p)).Pairwise
      (Function.onFun IsRelPrime (fun j => height i-height j)) := by
  intro j hj k hk ne
  have a := height_diff i j (h.1 j hj)
  have b := height_diff i k (h.1 k hk)
  exact linear_relprime _ _ a.1 b.1 a.2.le b.2.le (h.2 j hj k hk ne)

theorem degree_product (s : Finset (Index p)) (i : Index p) (h : Regular i s)
    (q : Three p) (nz : q ≠ 0) :
    s.card + q.totalDegree ≤ ((∏ j ∈ s, (height i-height j))*q).totalDegree :=
  exact_degree height totalDegree (fun _ _ a b => totalDegree_mul_of_isDomain a b)
    s (height i) (fun j hj => height_diff i j (h.1 j hj)) q nz

def Aligned (F : Index p → Three p) (i j : Index p) :=
  height i-height j ∣ F i-F j

theorem glue (F : Index p → Three p) (d : ℕ) (s : Finset (Index p))
    (hdeg : ∀ i ∈ s, (F i).totalDegree ≤ d)
    (gen : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → Regular i t)
    (matchF : ∀ i ∈ s, ∀ j ∈ s, Aligned F i j) :
    ∃ P, Newton height totalDegree d P ∧ ∀ i ∈ s, P (height i) = F i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Newton.zero,by simp⟩
  | @insert i s hi ih =>
    have inc : s ⊆ insert i s := subset_insert _ _
    have reg := gen i (mem_insert_self _ _) s inc hi
    obtain ⟨P,hP,agree⟩ := ih (fun a ha => hdeg a (inc ha))
      (fun a ha t ht => gen a (inc ha) t (ht.trans inc))
      (fun a ha b hb => matchF a (inc ha) b (inc hb))
    by_cases e : P (height i) = F i
    · exact ⟨P,hP,by intro j hj; rcases mem_insert.mp hj with rfl|h; exact e; exact agree j h⟩
    have div : (∏ j ∈ s, (height i-height j)) ∣ F i-P (height i) := by
      apply prod_dvd_of_isRelPrime (independent i s reg)
      intro j hj
      have t := congruent hP (height i) (height j)
      rw [agree j hj] at t
      have b := dvd_sub (matchF i (mem_insert_self _ _) j (inc hj)) t
      simpa only [sub_sub_sub_cancel_right] using b
    obtain ⟨q,hq⟩ := div
    have nz : q ≠ 0 := by
      intro h
      rw [h,mul_zero] at hq
      exact e (sub_eq_zero.mp hq).symm
    have bd := degree_product s i reg q nz
    rw [← hq] at bd
    refine ⟨_,Newton.addTerm hP s q (bd.trans ((totalDegree_sub _ _).trans
      (max_le (hdeg i (mem_insert_self _ _)) (newton_eval d _ hP i)))),?_⟩
    simp only [Finset.mem_insert, forall_eq_or_imp]
    constructor
    · rw [← hq];ring
    · intro j hj
      have z : (∏ a ∈ s, (height j-height a)) = 0 :=
        prod_eq_zero hj (sub_self _)
      rw [z,zero_mul,add_zero,agree j hj]

theorem terminal (A : Finset (Fin 4 → ZMod p)) (hs : Sparse A) (hn : p^2 ≤ A.card)
    (F : Index p → Three p) (d : ℕ) (hd : d ≤ 3)
    (s T : Finset (Index p)) (large : d < s.card)
    (hdeg : ∀ i ∈ s ∪ T, (F i).totalDegree ≤ d)
    (gen : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → Regular i t)
    (matchF : ∀ i ∈ s ∪ T, ∀ j ∈ s, Aligned F i j)
    (genT : ∀ i ∈ T, Regular i s)
    (richT : ∀ i ∈ T, F i ≠ 0 ∧ Rich A i (F i)) :
    T.card ≤ p^3 := by
  obtain ⟨P,hP,h⟩ := glue F d s
    (fun i hi => hdeg i (mem_union_left _ hi)) gen
    (fun i hi => matchF i (mem_union_left _ hi))
  apply few_extensions A hs hn d hd P hP T
  intro i hi
  have e := propagate height F totalDegree d P hP s large h i
    ((totalDegree_sub _ _).trans (max_le (hdeg i (mem_union_right _ hi))
      (newton_eval d _ hP i))) (degree_product s i (genT i hi))
    (independent i s (genT i hi)) (matchF i (mem_union_right _ hi))
  rw [e]
  exact richT i hi

end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

def Off0 (x j y : Index p) : Prop :=
  ∀ r : ZMod p, height x-height y ≠ C r * (height x-height j)

theorem unequal_ratio (x j y : Index p) (ne : x ≠ j)
    (off : Off0 x j y) (r : ZMod p) :
    height y-height x ≠ C r * (height y-height j) := by
  intro e
  have rn : 1-r ≠ 0 := by
    intro h
    have hr := (sub_eq_zero.mp h).symm
    rw [hr,map_one,one_mul] at e
    exact ne (height_inj (sub_right_inj.mp e))
  apply off (-r/(1-r))
  have nz : (C (1-r) : Three p) ≠ 0 := by
    intro h
    have t := congrArg (eval (0 : Point p)) h
    simp [rn] at t
  apply mul_left_cancel₀ nz
  rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ rn,map_neg,map_sub,map_one]
  linear_combination -e

theorem regular_add (s : Finset (Index p)) (x y : Index p)
    (_hx : x ∉ s) (reg : Regular y s) (nonpar : y.1 ≠ x.1)
    (off : ∀ j ∈ s, Off0 x j y) : Regular y (insert x s) := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact nonpar
    · exact reg.1 _ h
  intro j hj k hk ne r e
  rcases mem_insert.mp hj with rfl|h
  · have hk' := (mem_insert.mp hk).resolve_left (Ne.symm ne)
    exact unequal_ratio _ _ _ ne (off _ hk') r e
  rcases mem_insert.mp hk with rfl|g
  · have rn : r ≠ 0 := by
      intro hr
      rw [hr,map_zero,zero_mul] at e
      exact (height_diff _ _ (reg.1 _ h)).1 e
    apply unequal_ratio _ _ _ (Ne.symm ne) (off _ h) r⁻¹
    rw [e,← mul_assoc,← map_mul,inv_mul_cancel₀ rn,map_one,one_mul]
  exact reg.2 _ h _ g ne r e

def Off (x j y : Index p) : Prop :=
  ∀ r t : ZMod p, height x-height y ≠ C r * (height x-height j) + C t

theorem off_zero {x j y : Index p} (h : Off x j y) : Off0 x j y := by
  intro r e
  apply h r 0
  rw [map_zero,add_zero,e]

open Classical in
theorem slope_count (x j : Index p) :
    (univ.filter fun y : Index p => ∃ r t : ZMod p,
      height x - height y = C r * (height x - height j) + C t).card ≤ p^2 := by
  let S := (univ : Finset (ZMod p × ZMod p)).image
    (fun z => height x - (C z.1 * (height x-height j) + C z.2))
  refine le_trans (b := S.card) ?_ (card_image_le.trans (by simp [ZMod.card,sq]))
  apply card_le_card_of_injOn height _ height_inj.injOn
  intro y hy
  obtain ⟨r,t,hr⟩ := (mem_filter.mp hy).2
  exact mem_image.mpr ⟨(r,t),mem_univ _,by dsimp;rw [← hr];ring⟩

open Classical in
noncomputable def blocked (s : Finset (Index p)) (x : Index p) :=
  (univ.filter fun y : Index p => y.1 = x.1) ∪
    s.biUnion (fun j => univ.filter (fun y : Index p => ∃ r t : ZMod p,
      height x - height y = C r * (height x - height j) + C t))

theorem blocked_size (s : Finset (Index p)) (x : Index p) :
    (blocked s x).card ≤ p + s.card*p^2 := by
  classical
  unfold blocked
  refine (card_union_le _ _).trans (Nat.add_le_add (parallel_count x) ?_)
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := s) (fun j _ => slope_count x j)

theorem unblocked (s : Finset (Index p)) (x y : Index p) (h : y ∉ blocked s x) :
    y.1 ≠ x.1 ∧ ∀ j ∈ s, Off x j y := by
  classical
  unfold blocked at h
  simp only [mem_union,mem_filter,mem_univ,true_and,mem_biUnion] at h
  exact ⟨fun e => h (.inl e),fun j hj r t e => h (.inr ⟨j,hj,r,t,e⟩)⟩

end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

def Clean (s : Finset (Index p)) :=
  ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → Regular i t

theorem reg_sub {i : Index p} {s t : Finset (Index p)} (h : Regular i s) (sub : t ⊆ s) :
    Regular i t :=
  ⟨fun j hj => h.1 j (sub hj),fun j hj k hk => h.2 j (sub hj) k (sub hk)⟩

theorem clean_insert {s : Finset (Index p)} {x : Index p} (cl : Clean s)
    (reg : Regular x s) : Clean (insert x s) := by
  intro i hi t ht hit
  have sub : t.erase x ⊆ s := by
    intro a ha
    exact (mem_insert.mp (ht (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
  rcases mem_insert.mp hi with rfl|h
  · apply reg_sub reg
    intro j hj
    exact sub (mem_erase.mpr ⟨by intro e; subst j; contradiction,hj⟩)
  have h0 := cl i h _ sub (fun e => hit (mem_of_mem_erase e))
  have h1 : Regular i (insert x (t.erase x)) := by
    apply regular_add _ _ _ (notMem_erase _ _) h0 (Ne.symm (reg.1 i h))
    intro j hj
    exact reg.2 i h j (sub hj) (by intro e; subst j; exact hit (mem_of_mem_erase hj))
  apply reg_sub h1
  intro j hj
  by_cases e : j = x
  · exact mem_insert.mpr (.inl e)
  · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨e,hj⟩))

theorem aligned_symm {F : Index p → Three p} {x y : Index p}
    (e : Aligned F x y) : Aligned F y x := by
  unfold Aligned at *
  obtain ⟨q,hq⟩ := e
  exact ⟨q,by linear_combination -hq⟩

end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

def Pool (N : Index p → Finset (Index p)) (F : Index p → Three p)
    (i : Index p) (t : ℕ) (u : Finset (Index p)) : Prop :=
  ∃ s : Finset (Index p), s.card + t = 4 ∧ s ⊆ N i ∧ u ⊆ N i ∧ Clean s ∧
    (∀ x ∈ s, ∀ y ∈ s, Aligned F x y) ∧
    (∀ x ∈ u, Regular x s ∧ ∀ y ∈ s, Aligned F x y)

theorem start_pool (N : Index p → Finset (Index p)) (F : Index p → Three p)
    (i : Index p) : Pool N F i 4 (N i) := by
  refine ⟨∅,by simp,empty_subset _,Subset.rfl,?_,?_,?_⟩
  · simp [Clean]
  · simp
  · simp [Regular]

theorem end_pool (A : Finset (Fin 4 → ZMod p)) (hs : Sparse A) (hn : p^2 ≤ A.card)
    (N : Index p → Finset (Index p)) (F : Index p → Three p) (i : Index p)
    (rich : ∀ x ∈ N i, F x ≠ 0 ∧ (F x).totalDegree ≤ 3 ∧ Rich A x (F x))
    (u : Finset (Index p)) (h : Pool N F i 0 u) : u.card ≤ p^3 := by
  obtain ⟨s,sz,ss,us,cl,align,cross⟩ := h
  apply terminal A hs hn F 3 le_rfl s u (by omega) _ cl
  · intro x hx y hy
    rcases mem_union.mp hx with a|b
    · exact align x a y hy
    · exact (cross x b).2 y hy
  · exact fun x hx => (cross x hx).1
  · exact fun x hx => ⟨(rich _ (us hx)).1,(rich _ (us hx)).2.2⟩
  · exact fun x hx => (rich _ (union_subset ss us hx)).2.1

theorem advance_pool (N : Index p → Finset (Index p)) (F : Index p → Three p)
    (i : Index p)
    (align : ∀ x ∈ N i, ∀ y ∈ N i, y ∈ N x → Off x i y → Aligned F y x)
    (t : ℕ) (u : Finset (Index p)) (h : Pool N F i (t+1) u)
    (x : Index p) (hx : x ∈ u) :
    ∃ v ⊆ u, Pool N F i t v ∧ u.card ≤ v.card + 5*p^2 + missing N i x := by
  classical
  obtain ⟨s,sz,ss,us,cl,pair,cross⟩ := h
  let D := blocked (insert i s) x
  let v := (u ∩ N x) \ D
  have sub : v ⊆ u := fun _ he => (mem_inter.mp (mem_sdiff.mp he).1).1
  have nx : x ∉ s := fun e => (cross x hx).1.1 x e rfl
  refine ⟨v,sub,⟨insert x s,?_,?_,sub.trans us,clean_insert cl (cross x hx).1,?_,?_⟩,?_⟩
  · rw [card_insert_of_notMem nx];omega
  · exact insert_subset (us hx) ss
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl|a'
    · rcases mem_insert.mp hb with rfl|b'
      · unfold Aligned; simp
      · exact (cross _ hx).2 _ b'
    rcases mem_insert.mp hb with rfl|b'
    · exact aligned_symm ((cross _ hx).2 _ a')
    · exact pair _ a' _ b'
  · intro y hy
    have m := mem_sdiff.mp hy
    have g := unblocked (insert i s) x y m.2
    have cy := cross y (sub hy)
    refine ⟨regular_add s x y nx cy.1 g.1 (fun j hj => off_zero (g.2 j (mem_insert_of_mem hj))),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj'
    · exact align _ (us hx) y (us (sub hy)) (mem_inter.mp m.1).2 (g.2 i (mem_insert_self _ _))
    · exact cy.2 _ hj'
  · have bd : D.card ≤ 5*p^2 := by
      have a : (insert i s).card ≤ 4 := by have := card_insert_le i s; omega
      have hp := (Fact.out : p.Prime).pos
      exact (blocked_size _ _).trans (by nlinarith [Nat.mul_le_mul_right (p^2) a])
    have cover : u ⊆ (v ∪ D) ∪ (N i \ N x) := by
      intro y hy
      by_cases a : y ∈ N x
      · by_cases b : y ∈ D
        · exact mem_union_left _ (mem_union_right _ b)
        exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hy,a⟩,b⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨us hy,a⟩)
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left bd _)) _))
end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

theorem edge_bound (A : Finset (Fin 4 → ZMod p)) (hs : Sparse A) (hn : p^2 ≤ A.card)
    (N : Index p → Finset (Index p)) (F : Index p → Index p → Three p)
    (rich : ∀ i, ∀ x ∈ N i, F i x ≠ 0 ∧ (F i x).totalDegree ≤ 3 ∧ Rich A x (F i x))
    (align : ∀ i, ∀ x ∈ N i, ∀ y ∈ N i, y ∈ N x → Off x i y → Aligned (F i) y x)
    (c : ℕ) (hc : 5 ≤ c)
    (bad : Index p → Finset (Index p)) (few : (∑ x, (bad x).card) ≤ c*p^7)
    (good : ∀ x y, y ∉ bad x → wedges N x y ≤ c*p^3) :
    (∑ i, (N i).card)^2 ≤ 16^4*(c^2+4*c)*p^15 := by
  have hp := (Fact.out : p.Prime).pos
  have card : Fintype.card (Index p) = p^4 := by
    simp [Index,Point,ZMod.card];ring
  apply compatible_edges N p c hp card bad few good (fun i => Pool N (F i) i)
  · exact fun i => start_pool N (F i) i
  · intro i u h
    exact (end_pool A hs hn N (F i) i (rich i) u h).trans (Nat.le_mul_of_pos_left _ (by omega))
  · intro i t u h x hx
    obtain ⟨v,sub,hv,loss⟩ := advance_pool N (F i) i (align i) t u h x hx
    have scale : 5*p^2 ≤ c*p^3 := Nat.mul_le_mul hc (by simpa using Nat.pow_le_pow_right hp (show 2 ≤ 3 by decide))
    exact ⟨v,sub,hv,by omega⟩
end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]
abbrev V4 (p : ℕ) := Fin 4 → ZMod p

theorem index_card : Fintype.card (Index p) = p^4 := by
  simp [Index,Point,ZMod.card]; ring

def pairs (N : Index p → Finset (Index p)) :=
  univ.filter (fun ij : Index p × Index p => ij.2 ∈ N ij.1)

theorem pairs_card (N : Index p → Finset (Index p)) :
    (pairs N).card = ∑ i, (N i).card := by
  unfold pairs
  rw [card_filter,Fintype.sum_prod_type]
  simp

def budget (c : ℕ) := 2*(16^4*(c^2+4*c))+2*c^2+400

theorem exceptional_size (N B : Index p → Finset (Index p)) (c : ℕ)
    (edge : (∑ i, (N i).card)^2 ≤ 16^4*(c^2+4*c)*p^15)
    (few : (∑ i, (B i).card) ≤ c*p^7) :
    (pairs N ∪ pairs B).card^2 ≤ budget c*p^15 := by
  have hb := few
  have hp := (Fact.out : p.Prime).pos
  refine (Nat.pow_le_pow_left (card_union_le _ _) 2).trans ?_
  rw [pairs_card,pairs_card]
  refine (two_sq _ _).trans ?_
  unfold budget
  nlinarith only [edge,Nat.pow_le_pow_left hb 2,
    Nat.mul_le_mul_left (c^2*p^14) (show 1 ≤ p from hp),Nat.zero_le (p^15)]

def mass (A : Finset (V4 p)) (w : Index p → V4 p → ℕ) (i : Index p) :=
  ∑ x ∈ A, w i x

theorem incidence (A : Finset (V4 p)) (w : Index p → V4 p → ℕ)
    (sub : ∀ i x, w i x ≤ hit i x) (E : Finset (Index p × Index p))
    (ordinary : ∀ ij : Index p × Index p, ij ∉ E →
      ∑ x ∈ A, w ij.1 x * w ij.2 x ≤ 9) :
    (∑ i, mass A w i)^2 ≤ A.card*(9*p^8 + ∑ ij ∈ E, common A ij) := by
  unfold mass
  rw [sum_comm]
  refine (cs_ones A (fun x => ∑ i, w i x)).trans (Nat.mul_le_mul_left _ ?_)
  have eq (x) : (∑ i, w i x)^2 = ∑ ij : Index p × Index p, w ij.1 x * w ij.2 x := by
    rw [sq,Fintype.sum_prod_type (α₁ := Index p) (α₂ := Index p),sum_mul_sum]
  simp_rw [eq]
  rw [sum_comm]
  have each (ij : Index p × Index p) :
      ∑ x ∈ A, w ij.1 x * w ij.2 x ≤ 9 + if ij ∈ E then common A ij else 0 := by
    by_cases h : ij ∈ E
    · rw [if_pos h]
      exact (sum_le_sum (s := A) (fun x _ => Nat.mul_le_mul (sub ij.1 x) (sub ij.2 x))).trans
        (Nat.le_add_left _ _)
    · rw [if_neg h,add_zero];exact ordinary ij h
  refine (sum_le_sum (s := univ) (fun ij _ => each ij)).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    card_univ,Fintype.card_prod,index_card,smul_eq_mul]
  exact le_of_eq (by ring)

end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

theorem restore (n r p s t m c : ℕ) (hr : r^2 ≤ n)
    (inc : s^2 ≤ n*(9*p^8 + t)) (hm : m ≤ 10*r*p^4 + 3*s) :
    m^2 ≤ budget c*n*(budget c*p^8+t) := by
  have scale : 400 ≤ budget c := by unfold budget; omega
  have h1 : 362*n*p^8 + 18*n*t ≤ budget c*n*(budget c*p^8+t) := by
    calc
      _ ≤ 400*n*(400*p^8+t) := by
        nlinarith only [Nat.zero_le (n*p^8),Nat.zero_le (n*t)]
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ scale)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ scale) _)
  refine (Nat.pow_le_pow_left hm 2).trans ((two_sq _ _).trans ?_)
  nlinarith only [h1,inc,Nat.mul_le_mul_right (p^8) hr]

structure Data (A : Finset (V4 p)) (c : ℕ) where
  N : Index p → Finset (Index p)
  B : Index p → Finset (Index p)
  F : Index p → Index p → Three p
  w : Index p → V4 p → ℕ
  r : ℕ
  rp : 1 ≤ r
  rs : r^2 ≤ A.card
  sub : ∀ i x, w i x ≤ hit i x
  major : ∀ (a : Point p) (b : ZMod p) (G : Three p), G ≠ 0 → G.totalDegree ≤ 3 →
    (((A.filter fun x => level a x = b).image tail3).filter
      fun y => eval y G = 0).card ≤ 9*r + 3*mass A w (a,b)
  rich : ∀ i, ∀ x ∈ N i, F i x ≠ 0 ∧ (F i x).totalDegree ≤ 3 ∧ Rich A x (F i x)
  align : ∀ i, ∀ x ∈ N i, ∀ y ∈ N i, y ∈ N x → Off x i y → Aligned (F i) y x
  few : (∑ x, (B x).card) ≤ c*p^7
  good : ∀ x y, y ∉ B x → wedges N x y ≤ c*p^3
  ordinary : ∀ ij : Index p × Index p, ij ∉ pairs N ∪ pairs B →
      ∑ x ∈ A, w ij.1 x * w ij.2 x ≤ 9

def Geometry (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (V4 p)),
    Green68.MeetsLinesInAtMost 2 A → Sparse A → 2*p^2 < A.card → 8*p < A.card →
    Nonempty (Data A c)

theorem geometry_pairs (c : ℕ) (hc : 5 ≤ c) (g : Geometry c) : PairEstimate (budget c) := by
  intro p inst A cap sparse big hn
  obtain ⟨D⟩ := g p A cap sparse big hn
  have e := edge_bound A sparse (by omega) D.N D.F D.rich D.align c hc D.B D.few D.good
  refine ⟨fun a b => 9*D.r + 3*mass A D.w (a,b),pairs D.N ∪ pairs D.B,D.major,
    exceptional_size _ _ _ e D.few,?_⟩
  have inc := incidence A D.w D.sub _ D.ordinary
  apply restore _ _ _ _ _ _ _ D.rs inc
  have eq := Fintype.sum_prod_type (fun i : Index p => 9*D.r + 3*mass A D.w i)
  rw [← eq,sum_add_distrib,sum_const,card_univ,index_card,smul_eq_mul,← mul_sum]
  have hp := (Fact.out : p.Prime).pos
  have hr := D.rp
  nlinarith only [show 0 < D.r*p^4 by positivity]

end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]
theorem h2_geometry (c : ℕ) (hc : 5 ≤ c) (g : Geometry c) :
  ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∀ A : Finset (Fin 4 → ZMod p),
    Green68.MeetsLinesInAtMost 2 A →
    (∀ G : MvPolynomial (Fin 4) (ZMod p), G ≠ 0 → G.totalDegree ≤ 3 →
      (A.filter fun y => MvPolynomial.eval y G = 0).card ^ 2 ≤ p ^ 2 * A.card) →
    ∃ (B : Finset (Fin 3 → ZMod p)) (φ : (Fin 3 → ZMod p) →ᵃ[ZMod p] (Fin 4 → ZMod p)),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2 * p * B.card ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3 := by
  exact h2_of_pairs (budget c) (by unfold budget; omega) (geometry_pairs c hc g)

abbrev Two (p : ℕ) := MvPolynomial (Fin 2) (ZMod p)
theorem const_unit_two (f : Two p) (nz : f ≠ 0) (hd : f.totalDegree = 0) : IsUnit f := by
  have e := totalDegree_eq_zero_iff_eq_C.mp hd
  have h : f.coeff 0 ≠ 0 := by
    intro t
    rw [t,map_zero] at e
    exact nz e
  exact e.symm ▸ (isUnit_iff_ne_zero.mpr h).map (C : ZMod p →+* Two p)

theorem linear_relprime_two (f g : Two p) (fnz : f ≠ 0) (gnz : g ≠ 0)
    (fd : f.totalDegree ≤ 1) (gd : g.totalDegree ≤ 1)
    (ne : ∀ r : ZMod p, f ≠ C r * g) : IsRelPrime f g := by
  intro q hq tq
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := tq
  have qnz : q ≠ 0 := by intro e; apply fnz; rw [ha,e,zero_mul]
  have anz : a ≠ 0 := by intro e; apply fnz; rw [ha,e,mul_zero]
  have bnz : b ≠ 0 := by intro e; apply gnz; rw [hb,e,mul_zero]
  by_cases h : q.totalDegree = 0
  · exact const_unit_two q qnz h
  rw [ha,totalDegree_mul_of_isDomain qnz anz] at fd
  rw [hb,totalDegree_mul_of_isDomain qnz bnz] at gd
  have ea := totalDegree_eq_zero_iff_eq_C.mp (show a.totalDegree = 0 by omega)
  have eb := totalDegree_eq_zero_iff_eq_C.mp (show b.totalDegree = 0 by omega)
  have t : b.coeff 0 ≠ 0 := by intro e; rw [e,map_zero] at eb; exact bnz eb
  exfalso
  apply ne (a.coeff 0 / b.coeff 0)
  calc
    f = q * C (a.coeff 0) := by rw [← ea,ha]
    _ = C (a.coeff 0 / b.coeff 0) * (q * C (b.coeff 0)) := by
      rw [mul_left_comm, ← map_mul,div_mul_cancel₀ _ t]
    _ = _ := by rw [← eb,← hb]

theorem linear_factor_count (G : Two p) (nz : G ≠ 0) (dg : G.totalDegree ≤ 3)
    (s : Finset (Two p)) (lin : ∀ f ∈ s, f.totalDegree = 1)
    (different : ∀ f ∈ s, ∀ g ∈ s, f ≠ g → ∀ r : ZMod p, f ≠ C r*g)
    (div : ∀ f ∈ s, f ∣ G) : s.card ≤ 3 := by
  classical
  have nn (f) (hf : f ∈ s) : f ≠ 0 := by
    intro e
    have h := lin f hf
    simp [e] at h
  have ind : (s : Set (Two p)).Pairwise (Function.onFun IsRelPrime id) := by
    intro f hf g hg h
    exact linear_relprime_two f g (nn f hf) (nn g hg) (lin f hf).le (lin g hg).le
      (different f hf g hg h)
  obtain ⟨q,hq⟩ := prod_dvd_of_isRelPrime ind div
  have qnz : q ≠ 0 := by intro e; apply nz;rw [hq,e,mul_zero]
  have bound := exact_degree (fun f : Two p => -f) totalDegree
    (fun _ _ a b => totalDegree_mul_of_isDomain a b) s 0
    (fun f hf => by simpa using And.intro (nn f hf) (lin f hf)) q qnz
  simp only [zero_sub,neg_neg] at bound
  rw [hq] at dg
  exact (Nat.le_add_right _ _).trans (bound.trans dg)
end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem pencil_lines (f g : Two p) (df : f.totalDegree ≤ 3) (dg : g.totalDegree ≤ 3)
    (ne : ∀ r : ZMod p, f ≠ C r*g)
    (s : Finset (Two p)) (lin : ∀ a ∈ s, a.totalDegree = 1)
    (diff : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ r : ZMod p, a ≠ C r*b)
    (witness : ∀ a ∈ s, ∃ r : ZMod p, a ∣ f-C r*g) :
    s.card ≤ 3*p := by
  let T := fun r : ZMod p => s.filter fun a => a ∣ f-C r*g
  have cover : s ⊆ univ.biUnion T := by
    intro a ha
    obtain ⟨r,hr⟩ := witness a ha
    exact mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨ha,hr⟩⟩
  have b (r : ZMod p) : (T r).card ≤ 3 := by
    have sub : T r ⊆ s := filter_subset _ _
    apply linear_factor_count (f-C r*g) (sub_ne_zero.mpr (ne r)) _ (T r)
      (fun a ha => lin a (sub ha)) (fun a ha b hb => diff a (sub ha) b (sub hb))
      (fun a ha => (mem_filter.mp ha).2)
    exact (totalDegree_sub _ _).trans (max_le df ((totalDegree_mul _ _).trans (by simpa using dg)))
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  simpa [ZMod.card,mul_comm] using sum_le_sum (s := univ) (fun r _ => b r)

open Classical in
theorem pencil_wedges (N : Index p → Finset (Index p)) (x y : Index p)
    (f g : Two p) (df : f.totalDegree ≤ 3) (dg : g.totalDegree ≤ 3)
    (ne : ∀ r : ZMod p, f ≠ C r*g)
    (s : Finset (Two p)) (lin : ∀ a ∈ s, a.totalDegree = 1)
    (diff : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ r : ZMod p, a ≠ C r*b)
    (witness : ∀ a ∈ s, ∃ r : ZMod p, a ∣ f-C r*g)
    (lift : Two p → Three p)
    (charts : ∀ z, x ∈ N z → y ∈ N z → y ∉ N x →
      ∃ L ∈ insert 1 s, ∃ a b : ZMod p,
       height z = height x + C a * lift L + C b * (height x-height y)) :
    wedges N x y ≤ 4*p^3 := by
  have sz := pencil_lines f g df dg ne s lin diff witness
  have hp := (Fact.out : p.Prime).pos
  have ins : (insert 1 s).card ≤ 4*p := by have := card_insert_le 1 s;omega
  let U := (insert 1 s) ×ˢ (univ : Finset (ZMod p × ZMod p))
  let P := fun z : Two p × ZMod p × ZMod p =>
    height x + C z.2.1 * lift z.1 + C z.2.2 * (height x-height y)
  have bu : U.card ≤ 4*p^3 := by
    simp only [U,card_product,card_univ,Fintype.card_prod,ZMod.card]
    exact (Nat.mul_le_mul_right _ ins).trans (le_of_eq (by ring))
  unfold wedges
  refine le_trans (b := (U.image P).card) ?_ (card_image_le.trans bu)
  apply card_le_card_of_injOn height _ height_inj.injOn
  intro z hz
  obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hz).2
  obtain ⟨L,hL,a,b,e⟩ := charts z h1 h2 h3
  exact mem_image.mpr ⟨(L,a,b),mem_product.mpr ⟨hL,mem_univ _⟩,e.symm⟩
end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

theorem affine_multiple (F G : Three p) (dg : G.totalDegree = 1)
    (df : F.totalDegree ≤ 1) (h : G ∣ F) :
    ∃ r : ZMod p, F = C r*G := by
  by_cases z : F = 0
  · exact ⟨0,by simp [z]⟩
  obtain ⟨q,hq⟩ := h
  have nz : q ≠ 0 := by intro e;apply z;rw [hq,e,mul_zero]
  have gn : G ≠ 0 := by intro e;apply z;rw [hq,e,zero_mul]
  rw [hq,totalDegree_mul_of_isDomain gn nz,dg] at df
  have eq := totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
  exact ⟨q.coeff 0,by rw [← eq,hq,mul_comm]⟩

theorem lift_chart (x y z : Index p) (ne : x.1 ≠ y.1)
    (restrict : Three p →+* Two p)
    (ker : ∀ f, restrict f = 0 → height x-height y ∣ f)
    (L : Three p) (d : L.totalDegree ≤ 1)
    (a : ZMod p)
    (h : restrict (height z-height x) = restrict (C a*L)) :
    ∃ b : ZMod p, height z = height x + C a*L + C b*(height x-height y) := by
  have dv := ker (height z-height x-C a*L) (by rw [map_sub,h,sub_self])
  have bound : (height z-height x-C a*L).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le (height_deg z) (height_deg x)))
      ((totalDegree_mul _ _).trans (by simpa using d)))
  obtain ⟨b,e⟩ := affine_multiple _ _ (height_diff x y ne).2 bound dv
  exact ⟨b,by linear_combination e⟩
end Green68Field

namespace Green68Field
open Finset MvPolynomial Green68Sprint Green68Section
variable {p : ℕ} [Fact p.Prime]

theorem pencil_factor (x y z : Index p) (F G H : Three p)
    (restrict : Three p →+* Two p) (eq : restrict (height x) = restrict (height y))
    (scalars : ∀ r : ZMod p, restrict (C r) = C r)
    (a b : ZMod p) (bn : b ≠ 0)
    (firstMatch : height z-height x ∣ F-C a*H)
    (secondMatch : height z-height y ∣ G-C b*H)
    (L : Two p) (lin : L ∣ restrict (height z-height x)) :
    L ∣ restrict F - C (a/b)*restrict G := by
  have t := lin.trans (map_dvd restrict firstMatch)
  have v := map_dvd restrict secondMatch
  rw [map_sub, ← eq, ← map_sub] at v
  have u := lin.trans v
  rw [map_sub,map_mul,scalars] at t u
  have w := dvd_sub t (dvd_mul_of_dvd_right u (C (a/b)))
  rw [mul_sub,← mul_assoc,← map_mul,div_mul_cancel₀ _ bn] at w
  simpa only [sub_sub_sub_cancel_right] using w
end Green68Field

namespace Green68Curve
open Finset MvPolynomial Module
section
variable {K : Type} [Field K]
abbrev Pt (K : Type) := Fin 2 → K
abbrev Poly (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev W (K : Type) [Field K] (n : ℕ) := ↥(restrictTotalDegree (Fin 2) K n)
def Tri (n : ℕ) := {x : Fin (n+1) × Fin (n+1) // x.1.val + x.2.val ≤ n}
instance (n : ℕ) : Fintype (Tri n) := by unfold Tri;infer_instance

noncomputable def triEquiv (n : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ n} ≃ Tri n where
  toFun m := by
    have h := m.property
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
    exact ⟨(⟨m.val 0,by omega⟩,⟨m.val 1,by omega⟩),h⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm (fun i => if i = 0 then x.val.1.val else x.val.2.val),by
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
    simpa using x.property⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> simp
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp

theorem dim (K : Type) [Field K] (n : ℕ) :
    finrank K (W K n) = Fintype.card (Tri n) := by
  exact (finrank_eq_nat_card_basis (basisRestrictSupport K
    {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ n})).trans
    ((Nat.card_congr (triEquiv n)).trans Nat.card_eq_fintype_card)

theorem dims (d : ℕ) (h : d ≤ 3) :
    Fintype.card (Tri 9) + Fintype.card (Tri (9-d-d)) ≤
    9 + Fintype.card (Tri (9-d)) + Fintype.card (Tri (9-d)) := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem degW {n : ℕ} (f : W K n) : f.val.totalDegree ≤ n :=
  (mem_restrictTotalDegree _ _ _).mp f.property

noncomputable def times {d m n : ℕ} (f : Poly K) (df : f.totalDegree ≤ d) (sz : d+m ≤ n) :
    W K m →ₗ[K] W K n where
  toFun a := ⟨f * a.val,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul _ _).trans ((Nat.add_le_add df (degW a)).trans sz))⟩
  map_add' a b := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' c a := by apply Subtype.ext; exact mul_smul_comm _ _ _

noncomputable def ev (s : Finset (Pt K)) : W K 9 →ₗ[K] (s → K) where
  toFun f x := eval x.val f.val
  map_add' a b := by funext x; exact map_add _ _ _
  map_smul' c a := by
    funext x
    change eval x.val (c • a.val) = c * eval x.val a.val
    rw [smul_eq_C_mul,map_mul,eval_C]

theorem interpolate_ten (s : Finset (Pt K)) (hs : s.card = 10) :
    Function.Surjective (ev s) := by
  classical
  have delta (x : s) : ∃ P : W K 9, ∀ y : s, ev s P y = if x = y then 1 else 0 := by
    let j : Pt K → Fin 2 := fun y => if x.val 0 = y 0 then 1 else 0
    let L : Pt K → Poly K := fun y => X (j y) - C (y (j y))
    let P := ∏ y ∈ s.erase x.val, L y
    have nz : eval x.val P ≠ 0 := by
      unfold P
      rw [map_prod]
      apply prod_ne_zero_iff.mpr
      intro y hy
      simp only [L,map_sub,eval_X,eval_C]
      apply sub_ne_zero.mpr
      intro e
      apply (mem_erase.mp hy).1
      funext i
      by_cases h : x.val 0 = y 0
      · have z : x.val 1 = y 1 := by simpa [j,h] using e
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl|rfl
        · exact h.symm
        · exact z.symm
      · simp [j,h] at e
    have deg : P.totalDegree ≤ 9 := by
      refine (totalDegree_finsetProd _ _).trans ?_
      have h (y : Pt K) : (L y).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
      simpa [card_erase_of_mem x.property,hs] using
        sum_le_sum (s := s.erase x.val) (fun y _ => h y)
    refine ⟨⟨C (eval x.val P)⁻¹ * P,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_mul _ _).trans (by simpa using deg))⟩,?_⟩
    intro y
    change eval y.val (C (eval x.val P)⁻¹ * P) = _
    rw [map_mul,eval_C]
    by_cases h : x = y
    · subst y; simp [nz]
    have z : eval y.val P = 0 := by
      unfold P
      rw [map_prod]
      exact prod_eq_zero (mem_erase.mpr ⟨fun e => h (Subtype.ext e.symm),y.property⟩)
        (by simp [L])
    simp [z,h]
  choose P hp using delta
  intro v
  refine ⟨∑ x : s, v x • P x,?_⟩
  funext y
  simp [map_sum,map_smul,hp]

theorem dimension_bound (s : Finset (Pt K)) (hs : s.card = 10)
    (f g : Poly K) (nf : f ≠ 0) (rel : IsRelPrime f g)
    (d : ℕ) (df : f.totalDegree = d) (dg : g.totalDegree ≤ d) (hd : d ≤ 3)
    (zeros : ∀ x ∈ s, eval x f = 0 ∧ eval x g = 0) : False := by
  let t := 9-d
  let u := t-d
  have sz : d+t ≤ 9 := by unfold t;omega
  have sz' : d+u ≤ t := by unfold u t;omega
  let M : (W K t × W K t) →ₗ[K] W K 9 :=
    (times f df.le sz).coprod (times g dg sz)
  let R : W K u →ₗ[K] (W K t × W K t) :=
    (-(times g dg sz')).prod (times f df.le sz')
  have syz : M.ker ≤ R.range := by
    rintro ⟨a,b⟩ h
    have e : f*a.val + g*b.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp h)
    have dv : f ∣ g*b.val := by
      rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    obtain ⟨q,hq⟩ := rel.dvd_of_dvd_mul_left dv
    have qd : q.totalDegree ≤ u := by
      by_cases qz : q = 0
      · simp [qz]
      have hdb := degW b
      rw [hq,totalDegree_mul_of_isDomain nf qz,df] at hdb
      unfold u
      omega
    refine ⟨⟨q,(mem_restrictTotalDegree _ _ _).mpr qd⟩,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change -(g*q) = a.val
      apply mul_left_cancel₀ nf
      rw [hq] at e
      linear_combination -e
    · exact Subtype.ext hq.symm
  have van : M.range ≤ (ev s).ker := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    rw [LinearMap.mem_ker]
    funext x
    change eval x.val (f*a.val + g*b.val) = 0
    simp [(zeros _ x.property).1,(zeros _ x.property).2]
  have h1 := Submodule.finrank_mono syz
  have h2 := R.finrank_range_le
  have h3 := Submodule.finrank_mono van
  have h4 := M.finrank_range_add_finrank_ker
  have h5 := (ev s).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (interpolate_ten s hs),finrank_top,finrank_pi,
    Fintype.card_coe,hs,dim] at h5
  rw [finrank_prod,dim] at h4
  rw [dim] at h2
  have h6 := dims d hd
  unfold u t at *
  omega

theorem nine (s : Finset (Pt K)) (f g : Poly K) (nf : f ≠ 0) (ng : g ≠ 0)
    (rel : IsRelPrime f g) (df : f.totalDegree ≤ 3) (dg : g.totalDegree ≤ 3)
    (zeros : ∀ x ∈ s, eval x f = 0 ∧ eval x g = 0) : s.card ≤ 9 := by
  by_contra! h
  obtain ⟨t,sub,ht⟩ := exists_subset_card_eq (show 10 ≤ s.card from h)
  rcases le_total g.totalDegree f.totalDegree with a|a
  · exact dimension_bound t ht f g nf rel _ rfl a df (fun x hx => zeros x (sub hx))
  · exact dimension_bound t ht g f ng rel.symm _ rfl a dg
      (fun x hx => (zeros x (sub hx)).symm)

def NoLine (f : Poly K) : Prop := ∀ q : Poly K, q ∣ f → q.totalDegree ≠ 1

theorem constant_unit (q : Poly K) (nz : q ≠ 0) (h : q.totalDegree = 0) : IsUnit q := by
  have e := totalDegree_eq_zero_iff_eq_C.mp h
  have c : q.coeff 0 ≠ 0 := by intro t;rw [t,map_zero] at e;exact nz e
  exact e.symm ▸ (isUnit_iff_ne_zero.mpr c).map (C : K →+* Poly K)

theorem ordinary_coprime (f g : Poly K) (nf : f ≠ 0) (ng : g ≠ 0)
    (df : f.totalDegree ≤ 3) (dg : g.totalDegree ≤ 3)
    (lf : NoLine f) (lg : NoLine g)
    (different : ∀ c : K, f ≠ C c*g) : IsRelPrime f g := by
  intro q hq tq
  have qnz : q ≠ 0 := by intro e;rw [e,zero_dvd_iff] at hq;exact nf hq
  by_cases h : q.totalDegree = 0
  · exact constant_unit q qnz h
  have nl := lf q hq
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := tq
  have anz : a ≠ 0 := by intro e;apply nf;rw [ha,e,mul_zero]
  have bnz : b ≠ 0 := by intro e;apply ng;rw [hb,e,mul_zero]
  have la := lf a (by rw [ha]; exact dvd_mul_left _ _)
  have lb := lg b (by rw [hb]; exact dvd_mul_left _ _)
  rw [ha,totalDegree_mul_of_isDomain qnz anz] at df
  rw [hb,totalDegree_mul_of_isDomain qnz bnz] at dg
  have ea := totalDegree_eq_zero_iff_eq_C.mp (show a.totalDegree = 0 by omega)
  have eb := totalDegree_eq_zero_iff_eq_C.mp (show b.totalDegree = 0 by omega)
  have t : b.coeff 0 ≠ 0 := by intro e;rw [e,map_zero] at eb;exact bnz eb
  exfalso
  apply different (a.coeff 0 / b.coeff 0)
  calc
    f = q * C (a.coeff 0) := by rw [← ea,ha]
    _ = C (a.coeff 0 / b.coeff 0) * (q * C (b.coeff 0)) := by
      rw [mul_left_comm, ← map_mul,div_mul_cancel₀ _ t]
    _ = _ := by rw [← eb,← hb]

theorem ordinary_bound {α : Type*} (s : Finset α) (chart : α → Pt K)
    (inj : Set.InjOn chart s) (f g : Poly K) (nf : f ≠ 0) (ng : g ≠ 0)
    (df : f.totalDegree ≤ 3) (dg : g.totalDegree ≤ 3)
    (lf : NoLine f) (lg : NoLine g)
    (different : ∀ c : K, f ≠ C c*g)
    (zeros : ∀ x ∈ s, eval (chart x) f = 0 ∧ eval (chart x) g = 0) :
    s.card ≤ 9 := by
  classical
  rw [← card_image_of_injOn inj]
  apply nine _ f g nf ng (ordinary_coprime f g nf ng df dg lf lg different) df dg
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact zeros x hx

end
end Green68Curve

namespace Green68Curve
open Finset MvPolynomial Green68Field Green68Section
section
variable {K : Type} [Field K] {σ τ : Type}

theorem affine_degree (g : σ → MvPolynomial τ K)
    (lin : ∀ j, (g j).totalDegree ≤ 1) (P : MvPolynomial σ K) :
    (eval₂Hom C g P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [eval₂Hom_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine le_trans ?_ (le_totalDegree hm)
  unfold Finsupp.prod Finsupp.sum
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum ?_)
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (lin i))

theorem substitution_dvd (g : σ → MvPolynomial τ K) (ι : τ → σ) (D : MvPolynomial σ K)
    (vars : ∀ i, D ∣ X i - rename ι (g i)) (P : MvPolynomial σ K) :
    D ∣ P - rename ι (eval₂Hom C g P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,eval₂Hom_X']
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := vars i
    refine ⟨u * X i + rename ι (eval₂Hom C g p)*v,?_⟩
    linear_combination X i * hu + rename ι (eval₂Hom C g p) * hv

variable {p : ℕ} [Fact p.Prime]
noncomputable def rest (i j : Index p) (a : Fin 3) : Poly (ZMod p) :=
  C (i.2-j.2) + ∑ k : Fin 2, C (i.1 (a.succAbove k)-j.1 (a.succAbove k))*X k

noncomputable def solve (i j : Index p) (a : Fin 3) : Poly (ZMod p) :=
  -C (i.1 a - j.1 a)⁻¹ * rest i j a

noncomputable def vars (i j : Index p) (a : Fin 3) : Fin 3 → Poly (ZMod p) :=
  a.insertNth (solve i j a) (fun k => X k)

noncomputable def cut (i j : Index p) (a : Fin 3) : Three p →+* Poly (ZMod p) :=
  eval₂Hom C (vars i j a)

theorem cut_deg (i j : Index p) (a : Fin 3) (P : Three p) :
    (cut i j a P).totalDegree ≤ P.totalDegree := by
  apply affine_degree
  intro b
  refine Fin.succAboveCases a ?_ (fun k => ?_) b
  · simp only [vars,Fin.insertNth_apply_same,solve]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg,totalDegree_C,zero_add]
    refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C];omega) (totalDegree_finsetSum_le ?_))
    intro k _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  · simp [vars]

theorem split_height (i j : Index p) (a : Fin 3) :
    height i-height j = C (i.1 a-j.1 a)*X a + rename a.succAbove (rest i j a) := by
  unfold height rest
  rw [Fin.sum_univ_succAbove (fun k => C (i.1 k)*X k) a,
      Fin.sum_univ_succAbove (fun k => C (j.1 k)*X k) a]
  simp only [map_add,map_sum,map_mul,rename_X,rename_C,map_sub,sub_mul,sum_sub_distrib]
  ring

theorem split_solve (i j : Index p) (a : Fin 3) (ha : i.1 a ≠ j.1 a) :
    C (i.1 a-j.1 a) * solve i j a = -rest i j a := by
  unfold solve
  rw [← mul_assoc,mul_neg,← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr ha),map_one,neg_one_mul]

theorem cut_lift (i j : Index p) (a : Fin 3) (P : Poly (ZMod p)) :
    cut i j a (rename a.succAbove P) = P := by
  have h : (cut i j a).comp (rename a.succAbove).toRingHom =
      RingHom.id (Poly (ZMod p)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [cut]
    · intro k; simp [cut,vars]
  exact DFunLike.congr_fun h P

theorem cut_eq (i j : Index p) (a : Fin 3) (ha : i.1 a ≠ j.1 a) :
    cut i j a (height i) = cut i j a (height j) := by
  rw [← sub_eq_zero,← map_sub,split_height i j a,map_add,map_mul,cut_lift]
  simp only [cut,eval₂Hom_C,eval₂Hom_X',vars,Fin.insertNth_apply_same]
  rw [split_solve i j a ha,neg_add_cancel]

theorem congr_cut (i j : Index p) (a : Fin 3) (ha : i.1 a ≠ j.1 a) (P : Three p) :
    height i-height j ∣ P - rename a.succAbove (cut i j a P) := by
  apply substitution_dvd
  intro b
  refine Fin.succAboveCases a ?_ (fun k => ?_) b
  · simp only [vars,Fin.insertNth_apply_same]
    refine ⟨C (i.1 a-j.1 a)⁻¹,?_⟩
    rw [split_height i j a]
    simp only [solve,map_mul,map_neg,rename_C]
    rw [add_mul,mul_right_comm (C _) (X a),← map_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr ha),map_one]
    ring
  · simp [vars]

theorem cut_kernel (i j : Index p) (a : Fin 3) (ha : i.1 a ≠ j.1 a)
    (P : Three p) (h : cut i j a P = 0) : height i-height j ∣ P := by
  simpa only [h,map_zero,sub_zero] using congr_cut i j a ha P
end
end Green68Curve

namespace Green68Curve
open Finset MvPolynomial Green68Field Green68Section
variable {p : ℕ} [Fact p.Prime]
abbrev V (p : ℕ) := Fin 4 → ZMod p

def project (a : Fin 3) (x : V p) : Pt (ZMod p) := (tail3 x) ∘ a.succAbove

theorem eval_cut (i j : Index p) (a : Fin 3) (ha : i.1 a ≠ j.1 a)
    (x : V p) (hi : level i.1 x = i.2) (hj : level j.1 x = j.2)
    (F : Three p) :
    eval (project a x) (cut i j a F) = eval (tail3 x) F := by
  have t := map_dvd (eval (tail3 x)) (congr_cut i j a ha F)
  rw [map_sub,(height_eval i x).mpr hi,(height_eval j x).mpr hj,sub_self,
    zero_dvd_iff,map_sub,eval_rename,sub_eq_zero] at t
  exact t.symm

theorem project_injective (i j : Index p) (a : Fin 3) (ha : i.1 a ≠ j.1 a)
    (s : Finset (V p)) (sub : ∀ x ∈ s, level i.1 x = i.2 ∧ level j.1 x = j.2) :
    Set.InjOn (project (p := p) a) (s : Set (V p)) := by
  intro x hx y hy h
  have e (P : Three p) : eval (tail3 x) P = eval (tail3 y) P := by
    rw [← eval_cut i j a ha x (sub x hx).1 (sub x hx).2,
      ← eval_cut i j a ha y (sub y hy).1 (sub y hy).2,h]
  funext k
  refine Fin.cases ?_ (fun b => ?_) k
  · exact ((height_eval i x).mpr (sub x hx).1).symm.trans
      ((e (height i)).trans ((height_eval i y).mpr (sub y hy).1))
  · simpa [tail3] using e (X b)

noncomputable def chosen (i : Index p) (F : Three p) (x : V p) : ℕ :=
  if level i.1 x = i.2 ∧ eval (tail3 x) F = 0 then 1 else 0

theorem chosen_hit (i : Index p) (F : Three p) (x : V p) :
    chosen i F x ≤ hit i x := by
  unfold chosen hit
  split_ifs <;> simp_all

theorem ordinary_sections (A : Finset (V p)) (i j : Index p) (a : Fin 3)
    (ha : i.1 a ≠ j.1 a) (F G : Three p) (df : F.totalDegree ≤ 3) (dg : G.totalDegree ≤ 3)
    (nf : cut i j a F ≠ 0) (ng : cut i j a G ≠ 0)
    (lf : NoLine (cut i j a F)) (lg : NoLine (cut i j a G))
    (diff : ∀ c : ZMod p, cut i j a F ≠ C c * cut i j a G) :
    ∑ x ∈ A, chosen i F x * chosen j G x ≤ 9 := by
  let s := A.filter (fun x => (level i.1 x = i.2 ∧ eval (tail3 x) F = 0) ∧
    (level j.1 x = j.2 ∧ eval (tail3 x) G = 0))
  have eq : (∑ x ∈ A, chosen i F x * chosen j G x) = s.card := by
    unfold s
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    unfold chosen
    split_ifs <;> simp_all
  rw [eq]
  have sub (x) (hx : x ∈ s) := (mem_filter.mp hx).2
  apply ordinary_bound s (project a)
    (project_injective i j a ha s (fun x hx => ⟨(sub x hx).1.1,(sub x hx).2.1⟩))
    _ _ nf ng ((cut_deg i j a F).trans df) ((cut_deg i j a G).trans dg) lf lg diff
  intro x hx
  obtain ⟨⟨hi,hf⟩,⟨hj,hg⟩⟩ := sub x hx
  rw [eval_cut i j a ha x hi hj,eval_cut i j a ha x hi hj]
  exact ⟨hf,hg⟩
end Green68Curve

namespace Green68Link
open Finset MvPolynomial Green68Sprint Green68Section Green68Field Green68Curve
variable {p : ℕ} [Fact p.Prime]

theorem transversal (x i y : Index p) (a : Fin 3) (ha : x.1 a ≠ y.1 a)
    (ni : x.1 ≠ i.1) (off : Off x i y) :
    (cut x y a (height x-height i)).totalDegree = 1 := by
  have dg := height_diff x i ni
  have b := (cut_deg x y a (height x-height i)).trans dg.2.le
  by_contra h
  have c := totalDegree_eq_zero_iff_eq_C.mp
    (show (cut x y a (height x-height i)).totalDegree = 0 by omega)
  let t := (cut x y a (height x-height i)).coeff 0
  have dvd := congr_cut x y a ha (height x-height i)
  rw [c,rename_C] at dvd
  have bd : (height x-height i-C t).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le dg.2.le (by rw [totalDegree_C];decide))
  obtain ⟨r,hr⟩ := affine_multiple _ _ (height_diff x y (fun e => ha (congrFun e a))).2 bd dvd
  have nz : r ≠ 0 := by
    intro z
    rw [z,map_zero,zero_mul,sub_eq_zero] at hr
    have H := dg.2
    rw [hr,totalDegree_C] at H
    contradiction
  apply off r⁻¹ (-(r⁻¹*t))
  rw [map_neg,map_mul,← sub_eq_add_neg,← mul_sub,hr,← mul_assoc,← map_mul,inv_mul_cancel₀ nz,map_one,one_mul]

theorem aligned_triangle (H : Index p → Three p) (i x y : Index p)
    (a : Fin 3) (ha : x.1 a ≠ y.1 a) (ni : x.1 ≠ i.1)
    (off : Off x i y) (nl : NoLine (cut x y a (H y)))
    (u v r : ZMod p)
    (hx : height i-height x ∣ H i-C u*H x)
    (hy : height i-height y ∣ H i-C v*H y)
    (edge : height x-height y ∣ H x-C r*H y) :
    height y-height x ∣ C v*H y-C u*H x := by
  let π := cut x y a
  have eq : π (height x) = π (height y) := cut_eq x y a ha
  have cc (b : ZMod p) : π (C b) = C b := eval₂Hom_C _ _ _
  have e := map_dvd π edge
  rw [map_sub,eq,sub_self,zero_dvd_iff,map_sub,map_mul,cc,sub_eq_zero] at e
  have t := map_dvd π hx
  have w := map_dvd π hy
  rw [map_sub,← eq] at w
  rw [map_sub] at t
  have dv := dvd_sub w t
  rw [map_sub,map_sub,map_mul,map_mul,cc,cc,e,← mul_assoc,← map_mul,
    sub_sub_sub_cancel_left,← sub_mul,← map_sub C] at dv
  have scale : u*r = v := by
    by_contra h
    have inv := dvd_mul_of_dvd_left dv (C (u*r-v)⁻¹)
    rw [mul_right_comm,← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr h),map_one,one_mul] at inv
    have d := transversal x i y a ha ni off
    change (π (height x-height i)).totalDegree = 1 at d
    rw [map_sub,← neg_sub (π (height i)),totalDegree_neg] at d
    exact nl _ inv d
  rw [← neg_sub (height x) (height y),neg_dvd]
  apply cut_kernel x y a ha
  change π _ = _
  rw [map_sub,map_mul,map_mul,cc,cc,e,← mul_assoc,← map_mul,scale,sub_self]
end Green68Link

namespace Green68Link
open Finset MvPolynomial Green68Sprint Green68Section Green68Field Green68Curve
variable {p : ℕ} [Fact p.Prime]

theorem representatives (T : Finset (Two p)) (deg : ∀ L ∈ T, L.totalDegree ≤ 1) :
    ∃ S ⊆ T, (∀ L ∈ S, L.totalDegree = 1) ∧
      (∀ L ∈ S, ∀ M ∈ S, L ≠ M → ∀ r : ZMod p, L ≠ C r*M) ∧
      ∀ f ∈ T, ∃ L ∈ insert 1 S, ∃ r : ZMod p, f = C r*L := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert f T hf ih =>
    obtain ⟨S,sub,diff,ind,cover⟩ := ih (fun L h => deg L (mem_insert_of_mem h))
    by_cases h : ∃ L ∈ insert 1 S, ∃ r : ZMod p, f = C r*L
    · refine ⟨S,sub.trans (subset_insert _ _),diff,ind,?_⟩
      intro g hg
      rcases mem_insert.mp hg with rfl|e
      · exact h
      exact cover _ e
    have df : f.totalDegree = 1 := by
      have b := deg f (mem_insert_self _ _)
      by_contra he
      have t := totalDegree_eq_zero_iff_eq_C.mp (show f.totalDegree = 0 by omega)
      exact h ⟨1,mem_insert_self _ _,f.coeff 0,by rw [mul_one];exact t⟩
    refine ⟨insert f S,insert_subset_insert f sub,?_,?_,?_⟩
    · intro g hg
      rcases mem_insert.mp hg with rfl|e
      · exact df
      exact diff _ e
    · intro L hl M hm n r e
      rcases mem_insert.mp hl with rfl|l
      · exact h ⟨M,mem_insert_of_mem ((mem_insert.mp hm).resolve_left (Ne.symm n)),r,e⟩
      rcases mem_insert.mp hm with rfl|m
      · have rn : r ≠ 0 := by
          intro z
          have a := diff L l
          rw [e,z,map_zero,zero_mul,totalDegree_zero] at a
          contradiction
        exact h ⟨L,mem_insert_of_mem l,r⁻¹,by
          rw [e,← mul_assoc,← map_mul,inv_mul_cancel₀ rn,map_one,one_mul]⟩
      exact ind _ l _ m n r e
    · intro g hg
      rcases mem_insert.mp hg with rfl|e
      · exact ⟨g,mem_insert_of_mem (mem_insert_self _ _),1,by simp⟩
      obtain ⟨L,hl,r,hr⟩ := cover g e
      exact ⟨L,insert_subset_insert 1 (subset_insert f S) hl,r,hr⟩

def Matches (H : Index p → Three p) (z x : Index p) (r : ZMod p) : Prop :=
  r ≠ 0 ∧ height z-height x ∣ H z-C r*H x

theorem reverse_match {H : Index p → Three p} {z x : Index p} {r : ZMod p}
    (h : Matches H z x r) : height z-height x ∣ H x-C r⁻¹*H z := by
  have t := dvd_mul_of_dvd_right h.2 (-C r⁻¹)
  rwa [mul_sub,neg_mul,← mul_assoc,neg_mul,← map_mul,inv_mul_cancel₀ h.1,
    map_one,neg_one_mul,sub_neg_eq_add,add_comm,← sub_eq_add_neg] at t

end Green68Link

namespace Green68Link
open Finset MvPolynomial Green68Sprint Green68Section Green68Field Green68Curve
variable {p : ℕ} [Fact p.Prime]

theorem common_neighbor_bound (H : Index p → Three p) (N : Index p → Finset (Index p))
    (matchN : ∀ z, ∀ x ∈ N z, ∃ r, Matches H z x r)
    (x y : Index p) (a : Fin 3) (ha : x.1 a ≠ y.1 a)
    (dx : (H x).totalDegree ≤ 3) (dy : (H y).totalDegree ≤ 3)
    (ne : ∀ r : ZMod p, cut x y a (H x) ≠ C r * cut x y a (H y)) :
    wedges N x y ≤ 4*p^3 := by
  classical
  let π := cut x y a
  let Z := univ.filter fun z => x ∈ N z ∧ y ∈ N z
  let U := fun z => π (height z-height x)
  have hu (z) : (U z).totalDegree ≤ 1 :=
    (cut_deg x y a _).trans ((totalDegree_sub _ _).trans
      (max_le (height_deg z) (height_deg x)))
  have deg : ∀ f ∈ Z.image U, f.totalDegree ≤ 1 := by
    intro f hf
    obtain ⟨z,_,rfl⟩ := mem_image.mp hf
    exact hu z
  obtain ⟨S,sub,lin,diff,cover⟩ := representatives (Z.image U) deg
  apply pencil_wedges N x y (π (H x)) (π (H y)) ((cut_deg _ _ _ _).trans dx)
    ((cut_deg _ _ _ _).trans dy) ne S lin diff _ (rename a.succAbove)
  · intro z hx hy _
    obtain ⟨L,hL,b,hb⟩ := cover (U z)
      (mem_image_of_mem U (mem_filter.mpr ⟨mem_univ _,hx,hy⟩))
    have ld : L.totalDegree ≤ 1 := by
      rcases mem_insert.mp hL with rfl|m
      · simp
      exact (lin L m).le
    refine ⟨L,hL,b,lift_chart x y z (fun e => ha (congrFun e a)) π
      (cut_kernel x y a ha) (rename a.succAbove L)
      ((totalDegree_rename_le _ _).trans ld) b ?_⟩
    change U z = cut x y a _
    rw [hb,map_mul,cut_lift]
    simp [cut]
  · intro L hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (sub hl)
    obtain ⟨hx,hy⟩ := (mem_filter.mp hz).2
    obtain ⟨u,hu'⟩ := matchN z x hx
    obtain ⟨v,hv⟩ := matchN z y hy
    exact ⟨u⁻¹/v⁻¹,pencil_factor x y z (H x) (H y) (H z) π
      (cut_eq x y a ha) (fun _ => eval₂Hom_C _ _ _) _ _ (inv_ne_zero hv.1)
      (reverse_match hu') (reverse_match hv) _ dvd_rfl⟩
end Green68Link

namespace Green68Link
open Finset MvPolynomial Green68Sprint Green68Section Green68Field Green68Curve
variable {p : ℕ} [Fact p.Prime]

def Clear (i j : Index p) (F G : Three p) : Prop :=
  ∃ a : Fin 3, i.1 a ≠ j.1 a ∧ cut i j a F ≠ 0 ∧ cut i j a G ≠ 0 ∧
    NoLine (cut i j a F) ∧ NoLine (cut i j a G)

structure Selected (A : Finset (V p)) (c : ℕ) where
  H : Index p → Three p
  B : Index p → Finset (Index p)
  r : ℕ
  rp : 1 ≤ r
  rs : r^2 ≤ A.card
  degree : ∀ i, (H i).totalDegree ≤ 3
  nonzero : ∀ i, H i ≠ 0
  rich : ∀ i, H i ≠ 1 → Rich A i (H i)
  major : ∀ (a : Point p) (b : ZMod p) (G : Three p), G ≠ 0 → G.totalDegree ≤ 3 →
    (((A.filter fun x => level a x = b).image tail3).filter
      fun y => eval y G = 0).card ≤ 9*r + 3*mass A (fun i => chosen i (H i)) (a,b)
  few : (∑ i, (B i).card) ≤ c*p^7
  clear : ∀ i j, j ∉ B i → H i ≠ 1 → H j ≠ 1 → Clear i j (H i) (H j)

variable {A : Finset (V p)} {c : ℕ}
namespace Selected
open Classical
noncomputable def N (D : Selected A c) (i : Index p) :=
  univ.filter fun j => j ∉ D.B i ∧ D.H i ≠ 1 ∧ D.H j ≠ 1 ∧ ∃ r, Matches D.H i j r

theorem edge (D : Selected A c) {i j} (h : j ∈ D.N i) :
    Clear i j (D.H i) (D.H j) ∧ D.H j ≠ 1 ∧ ∃ r, Matches D.H i j r := by
  obtain ⟨e,n,m,t⟩ := (mem_filter.mp h).2
  exact ⟨D.clear _ _ e n m,m,t⟩

noncomputable def scalar (D : Selected A c) (i j : Index p) : ZMod p :=
  if h : j ∈ D.N i then (D.edge h).2.2.choose else 1

theorem match_scalar (D : Selected A c) {i j} (h : j ∈ D.N i) :
    Matches D.H i j (D.scalar i j) := by
  rw [scalar,dif_pos h]
  exact (D.edge h).2.2.choose_spec

noncomputable def scaled (D : Selected A c) (i j : Index p) :=
  C (D.scalar i j) * D.H j

theorem scaled_rich (D : Selected A c) (i : Index p) (x : Index p) (hx : x ∈ D.N i) :
    D.scaled i x ≠ 0 ∧ (D.scaled i x).totalDegree ≤ 3 ∧ Rich A x (D.scaled i x) := by
  have nz := (D.match_scalar hx).1
  unfold scaled
  refine ⟨mul_ne_zero ?_ (D.nonzero _),(totalDegree_mul _ _).trans ?_,?_⟩
  · intro e
    have q := congrArg (eval (0 : Point p)) e
    simp [nz] at q
  · rw [totalDegree_C,zero_add]; exact D.degree _
  · simpa [Rich,nz] using D.rich x (D.edge hx).2.1

theorem coherent (D : Selected A c) (i x : Index p) (hx : x ∈ D.N i)
    (y : Index p) (hy : y ∈ D.N i) (e : y ∈ D.N x) (off : Off x i y) :
    Aligned (D.scaled i) y x := by
  obtain ⟨a,ha,_,_,_,nl⟩ := (D.edge e).1
  obtain ⟨b,hb,_⟩ := (D.edge hx).1
  exact aligned_triangle D.H i x y a ha (fun t => hb (congrFun t.symm b)) off nl
    _ _ _ (D.match_scalar hx).2 (D.match_scalar hy).2 (D.match_scalar e).2

theorem distinct (D : Selected A c) (i j : Index p) (no : j ∉ D.N i)
    (ok : j ∉ D.B i) (hi : D.H i ≠ 1) (hj : D.H j ≠ 1) (a : Fin 3)
    (ha : i.1 a ≠ j.1 a) (nz : cut i j a (D.H i) ≠ 0) :
    ∀ r : ZMod p, cut i j a (D.H i) ≠ C r * cut i j a (D.H j) := by
  intro r e
  apply no
  refine mem_filter.mpr ⟨mem_univ _,ok,hi,hj,r,?_,cut_kernel i j a ha _ ?_⟩
  · intro h;rw [h,map_zero,zero_mul] at e;exact nz e
  · rw [map_sub,map_mul,e,show cut i j a (C r) = C r from eval₂Hom_C _ _ _,sub_self]

theorem good (D : Selected A c) (hc : 5 ≤ c) (i j : Index p) (ok : j ∉ D.B i) :
    wedges D.N i j ≤ c*p^3 := by
  by_cases z : ∃ k, i ∈ D.N k ∧ j ∈ D.N k ∧ j ∉ D.N i
  · obtain ⟨k,ik,jk,no⟩ := z
    have ni := (D.edge ik).2.1
    have nj := (D.edge jk).2.1
    obtain ⟨a,ha,nz,_⟩ := D.clear i j ok ni nj
    exact (common_neighbor_bound D.H D.N (fun _ _ h => (D.edge h).2.2)
      i j a ha (D.degree i) (D.degree j) (D.distinct i j no ok ni nj a ha nz)).trans
      (Nat.mul_le_mul_right _ (by omega))
  · unfold wedges
    rw [eq_empty_of_forall_notMem (fun k hk => z ⟨k,(mem_filter.mp hk).2⟩)]
    simp

theorem ordinary (D : Selected A c) (ij : Index p × Index p)
    (h : ij ∉ pairs D.N ∪ pairs D.B) :
    ∑ x ∈ A, chosen ij.1 (D.H ij.1) x * chosen ij.2 (D.H ij.2) x ≤ 9 := by
  rcases ij with ⟨i,j⟩
  simp only [pairs,mem_union,mem_filter,mem_univ,true_and,not_or] at h
  by_cases hi : D.H i = 1
  · simp [chosen,hi]
  by_cases hj : D.H j = 1
  · simp [chosen,hj]
  obtain ⟨a,ha,ni,nj,li,lj⟩ := D.clear i j h.2 hi hj
  exact ordinary_sections A i j a ha (D.H i) (D.H j) (D.degree i) (D.degree j)
    ni nj li lj (D.distinct i j h.1 h.2 hi hj a ha ni)

noncomputable def data (D : Selected A c) (hc : 5 ≤ c) : Data A c :=
  ⟨D.N,D.B,D.scaled,(fun i => chosen i (D.H i)),D.r,D.rp,D.rs,
    (fun _ _ => chosen_hit _ _ _),D.major,D.scaled_rich,D.coherent,D.few,D.good hc,D.ordinary⟩
end Selected
end Green68Link

namespace Green68Select
open Finset MvPolynomial Green68Sprint Green68Section Green68Field Green68Curve Green68Link
variable {p : ℕ} [Fact p.Prime]

theorem affine_form (F : Three p) (d : F.totalDegree ≤ 1) :
    ∃ i : Index p, F = height i := by
  classical
  have terms (m) (h : m ∈ F.support) : ∃ i : Index p, monomial m (F.coeff m) = height i := by
    have b := (le_totalDegree h).trans d
    by_cases e : m.sum (fun _ n => n) = 1
    · obtain ⟨a,rfl⟩ := (Finsupp.sum_eq_one_iff _).mp e
      refine ⟨(fun j => if a = j then F.coeff (Finsupp.single a 1) else 0,0),?_⟩
      rw [← C_mul_X_eq_monomial]
      simp [height,apply_ite C,ite_mul]
    have z : m = 0 := by
      have hz : m.sum (fun _ n => n) = 0 := by omega
      rw [Finsupp.sum_fintype _ _ (by simp)] at hz
      ext j
      exact Nat.eq_zero_of_le_zero (hz ▸ (single_le_sum (f := fun k => m k)
        (fun _ _ => Nat.zero_le _) (mem_univ j)) : m j ≤ 0)
    subst m
    exact ⟨(0,F.coeff 0),by simp [height]⟩
  have aux (s : Finset (Fin 3 →₀ ℕ)) (h : s ⊆ F.support) :
      ∃ i : Index p, (∑ m ∈ s, monomial m (F.coeff m)) = height i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨(0,0),by simp [height]⟩
    | @insert m s hm ih =>
      obtain ⟨a,ha⟩ := terms m (h (mem_insert_self _ _))
      obtain ⟨b,hb⟩ := ih (fun _ he => h (mem_insert_of_mem he))
      refine ⟨(a.1+b.1,a.2+b.2),?_⟩
      rw [sum_insert hm,ha,hb]
      simp only [height,Pi.add_apply,map_add,add_mul,sum_add_distrib]
      ring
  obtain ⟨i,h⟩ := aux _ (Subset.refl _)
  exact ⟨i,F.as_sum.trans h⟩

theorem plane_cap (B : Finset (Point p)) (cap : Green68.MeetsLinesInAtMost 2 B)
    (i : Index p) (nz : height i ≠ 0) (zero : ∀ x ∈ B, eval x (height i) = 0) :
    B.card ≤ 2*p := by
  by_cases h : ∀ j, i.1 j = 0
  · have hi : i.2 ≠ 0 := by intro e;apply nz;simp [height,h,e]
    have he : B = ∅ := eq_empty_of_forall_notMem (fun x hx =>
      hi (by simpa [height,h] using zero x hx))
    simp [he]
  obtain ⟨a,ha⟩ := not_forall.mp h
  let b := a.succAbove 0
  let c := a.succAbove 1
  let f := fun x : Point p => x b
  have small (t : ZMod p) : (B.filter fun x => f x = t).card ≤ 2 := by
    by_contra! he
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (show 3 ≤ (B.filter fun x => f x = t).card from he)
    apply cap s (hs.trans (filter_subset _ _)) hc
    let u : Point p := a.insertNth ((-i.2-i.1 b*t)/i.1 a)
      (fun j => if j = 0 then t else 0)
    let v : Point p := a.insertNth ((-i.1 c)/i.1 a)
      (fun j => if j = 0 then 0 else 1)
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨u,v,?_⟩
    intro x hx
    obtain ⟨hB,ht⟩ := mem_filter.mp (hs hx)
    change x b = t at ht
    have eq := zero x hB
    simp only [height,map_add,map_sum,map_mul,eval_C,eval_X] at eq
    rw [Fin.sum_univ_succAbove _ a,Fin.sum_univ_two] at eq
    change i.2 + (i.1 a*x a + (i.1 b*x b + i.1 c*x c)) = 0 at eq
    rw [ht] at eq
    refine ⟨x c,?_⟩
    funext j
    refine Fin.succAboveCases a ?_ (fun k => ?_) j
    · simp [u,v]
      field_simp
      linear_combination eq
    · have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl|rfl
      · simpa [u,v] using ht
      · simp [u,v,c]
  have eq := card_eq_sum_card_fiberwise (f := f) (t := univ) (s := B) (fun _ _ => mem_univ _)
  exact eq.trans_le ((sum_le_sum (s := univ) (fun t _ => small t)).trans
    (by simp [ZMod.card,mul_comm]))
end Green68Select

namespace Green68Select
open Finset MvPolynomial Green68Sprint Green68Section Green68Field Green68Curve Green68Link
variable {p : ℕ} [Fact p.Prime]

noncomputable def pts (A : Finset (V p)) (i : Index p) (F : Three p) :=
  A.filter fun x => level i.1 x = i.2 ∧ eval (tail3 x) F = 0

theorem pts_image (A : Finset (V p)) (i : Index p) (F : Three p) :
    (((A.filter fun x => level i.1 x = i.2).image tail3).filter
      fun y => eval y F = 0).card ≤ (pts A i F).card := by
  refine le_trans (b := ((pts A i F).image tail3).card) (card_le_card ?_) card_image_le
  intro y hy
  obtain ⟨h,hf⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2,hf⟩,rfl⟩

theorem linear_cap (A : Finset (V p)) (cap : Green68.MeetsLinesInAtMost 2 A)
    (i : Index p) (F : Three p) (nz : F ≠ 0) (d : F.totalDegree ≤ 1) :
    (pts A i F).card ≤ 2*p := by
  obtain ⟨j,rfl⟩ := affine_form F d
  let S := pts A i (height j)
  have back (x) (hx : x ∈ S) := (in_graph i.1 i.2 x).mpr (mem_filter.mp hx).2.1
  have inj : Set.InjOn (tail3 (p := p)) (S : Set (V p)) := by
    intro x hx y hy e
    exact (back x hx).symm.trans ((congrArg (graph i.1 i.2) e).trans (back y hy))
  rw [← card_image_of_injOn inj]
  apply plane_cap _ _ j nz
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2.2
  · apply pullCap cap (graph_inj i.1 i.2)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [back x hx]
    exact (mem_filter.mp hx).1

theorem zeros_mul (A : Finset (V p)) (i : Index p) (F G : Three p) :
    (pts A i (F*G)).card ≤ (pts A i F).card + (pts A i G).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨a,b,h⟩ := mem_filter.mp hx
  rw [map_mul,mul_eq_zero] at h
  rcases h with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨a,b,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨a,b,h⟩)

theorem unit_empty (A : Finset (V p)) (i : Index p) (F : Three p) (u : IsUnit F) :
    (pts A i F).card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem (fun x hx =>
    (u.map (eval (tail3 x))).ne_zero (mem_filter.mp hx).2.2)

theorem factor_bound (A : Finset (V p)) (cap : Green68.MeetsLinesInAtMost 2 A)
    (i : Index p) (m : ℕ) (mp : 2*p ≤ m)
    (mx : ∀ F : Three p, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ 3 →
      (pts A i F).card ≤ m) (n : ℕ) (hn : n ≤ 3) (G : Three p)
    (nz : G ≠ 0) (dg : G.totalDegree ≤ n) : (pts A i G).card ≤ n*m := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases u : IsUnit G
    · rw [unit_empty A i G u];omega
    by_cases small : G.totalDegree ≤ 1
    · have pos : 0 < n := by
        by_contra! z
        exact u (const_unit G nz (by omega))
      exact (linear_cap A cap i G nz small).trans (mp.trans (Nat.le_mul_of_pos_left _ pos))
    by_cases irr : Irreducible G
    · exact (mx G irr (by omega) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have split : ∃ a b, G = a*b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
      by_contra! no
      exact irr ⟨u,fun a b e => or_iff_not_imp_left.mpr (no a b e)⟩
    obtain ⟨a,b,rfl,na,nb⟩ := split
    have anz := left_ne_zero_of_mul nz
    have bnz := right_ne_zero_of_mul nz
    have ap : a.totalDegree ≠ 0 := fun h => na (const_unit a anz h)
    have bp : b.totalDegree ≠ 0 := fun h => nb (const_unit b bnz h)
    rw [totalDegree_mul_of_isDomain anz bnz] at dg
    have ba := ih a.totalDegree (by omega) (by omega) a anz le_rfl
    have bb := ih b.totalDegree (by omega) (by omega) b bnz le_rfl
    exact (zeros_mul A i a b).trans ((Nat.add_le_add ba bb).trans
      (by rw [← add_mul];exact Nat.mul_le_mul_right _ dg))
end Green68Select

namespace Green68Select
open Finset MvPolynomial Green68Sprint Green68Section Green68Field Green68Curve Green68Link
variable {p : ℕ} [Fact p.Prime]

def Surface (F : Three p) : Prop :=
  F ≠ 0 ∧ Irreducible F ∧ 2 ≤ F.totalDegree ∧ F.totalDegree ≤ 3

theorem select_one (A : Finset (V p)) (cap : Green68.MeetsLinesInAtMost 2 A)
    (big : 2*p^2 < A.card) (i : Index p) :
    ∃ F : Three p, (F = 1 ∨ (Surface F ∧ Rich A i F)) ∧
      ∀ G : Three p, G ≠ 0 → G.totalDegree ≤ 3 →
        (pts A i G).card ≤ 9*Nat.sqrt A.card + 3*(pts A i F).card := by
  classical
  let r := Nat.sqrt A.card
  have hp : p ≤ r := Nat.le_sqrt.mpr (by nlinarith)
  have rp : 1 ≤ r := (Fact.out : p.Prime).pos.trans_le hp
  let P := fun n => ∃ F : Three p, Irreducible F ∧ 2 ≤ F.totalDegree ∧
    F.totalDegree ≤ 3 ∧ (pts A i F).card = n
  let m := Nat.findGreatest P A.card
  have mx (F : Three p) (irr : Irreducible F) (lo : 2 ≤ F.totalDegree)
      (hi : F.totalDegree ≤ 3) : (pts A i F).card ≤ m :=
    Nat.le_findGreatest (card_filter_le A _) ⟨F,irr,lo,hi,rfl⟩
  by_cases small : m ≤ 3*r
  · refine ⟨1,.inl rfl,?_⟩
    intro G nz dg
    have t := factor_bound A cap i (3*r) (by omega)
      (fun F a b c => (mx F a b c).trans small) 3 le_rfl G nz dg
    unfold r at t
    omega
  have pos : ∃ n ≤ A.card, P n := by
    by_contra! h
    have z : m = 0 := by
      unfold m
      apply Nat.eq_zero_of_not_pos
      intro hpos
      exact h m (Nat.findGreatest_le A.card) (Nat.findGreatest_of_ne_zero rfl (Nat.ne_of_gt hpos))
    omega
  obtain ⟨n,hn,hP⟩ := pos
  obtain ⟨F,irr,lo,hi,eq⟩ := Nat.findGreatest_spec hn hP
  change (pts A i F).card = m at eq
  have nz : F ≠ 0 := by intro e;rw [e,totalDegree_zero] at lo;omega
  refine ⟨F,.inr ⟨⟨nz,irr,lo,hi⟩,?_⟩,?_⟩
  · change 4*A.card ≤ (pts A i F).card^2
    rw [eq]
    have lt : A.card < (r+1)*(r+1) := Nat.lt_succ_sqrt _
    nlinarith [show 2*(r+1) ≤ m by omega]
  · intro G nG dG
    rw [eq]
    exact (factor_bound A cap i m (by omega) mx 3 le_rfl G nG dG).trans
      (Nat.le_add_left _ _)
end Green68Select

namespace Green68Select
open Finset MvPolynomial Green68Sprint Green68Section Green68Field Green68Curve Green68Link
variable {p : ℕ} [Fact p.Prime]

theorem cut_reverse (i j : Index p) (a : Fin 3) (ha : i.1 a ≠ j.1 a) (F : Three p) :
    cut i j a F = cut j i a F := by
  have t := map_dvd (cut i j a) (congr_cut j i a (Ne.symm ha) F)
  rwa [map_sub,cut_eq i j a ha,sub_self,zero_dvd_iff,map_sub,cut_lift,sub_eq_zero] at t

theorem symmetric_bound {α : Type*} [Fintype α] [DecidableEq α]
    (B : α → Finset α) (m : ℕ) (h : ∀ x, (B x).card ≤ m) :
    ∑ x, (B x ∪ univ.filter (fun y => x ∈ B y)).card ≤ 2*(Fintype.card α*m) := by
  have a := sum_le_sum (s := univ) (fun x _ => h x)
  simp only [sum_const,card_univ,smul_eq_mul] at a
  have b : (∑ x, (univ.filter (fun y => x ∈ B y)).card) = ∑ x, (B x).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  refine (sum_le_sum (s := univ) (fun x _ => card_union_le (B x)
    (univ.filter (fun y => x ∈ B y)))).trans ?_
  rw [sum_add_distrib,b]
  omega

def SurfaceBound (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : Index p) (F : Three p), Surface F →
    ∃ B : Finset (Index p), B.card ≤ c*p^3 ∧
      ∀ j : Index p, j ∉ B → i.1 ≠ j.1 ∧
        ∀ a : Fin 3, i.1 a ≠ j.1 a → cut i j a F ≠ 0 ∧ NoLine (cut i j a F)

theorem selected (c : ℕ) (b : SurfaceBound c) (A : Finset (V p))
    (cap : Green68.MeetsLinesInAtMost 2 A) (big : 2*p^2 < A.card) :
    Nonempty (Selected A (2*c+5)) := by
  classical
  choose H prop major using select_one A cap big
  have rich (i : Index p) (h : H i ≠ 1) := (prop i).resolve_left h
  have localB (i : Index p) : ∃ T : Finset (Index p), T.card ≤ c*p^3 ∧
      ∀ j : Index p, j ∉ T → H i ≠ 1 → i.1 ≠ j.1 ∧
        ∀ a : Fin 3, i.1 a ≠ j.1 a → cut i j a (H i) ≠ 0 ∧ NoLine (cut i j a (H i)) := by
    by_cases e : H i = 1
    · exact ⟨∅,by simp [e]⟩
    obtain ⟨T,n,t⟩ := b p i (H i) (rich i e).1
    exact ⟨T,n,fun j hj _ => t j hj⟩
  choose T small ok using localB
  let B := fun x => T x ∪ univ.filter (fun y => x ∈ T y)
  have pos := (Fact.out : p.Prime).pos
  have hr : p ≤ Nat.sqrt A.card := Nat.le_sqrt.mpr (by nlinarith)
  refine ⟨⟨H,B,Nat.sqrt A.card,pos.trans_le hr,by rw [sq];exact Nat.sqrt_le _,?_,?_,
    fun i h => (rich i h).2,?_,?_,?_⟩⟩
  · intro i
    rcases prop i with e|a
    · simp [e]
    exact a.1.2.2.2
  · intro i
    rcases prop i with e|a
    · simp [e]
    exact a.1.1
  · intro a d G nz dg
    have m : mass A (fun i => chosen i (H i)) (a,d) = (pts A (a,d) (H (a,d))).card := by
      simp only [mass,chosen,pts,card_filter]
    rw [m]
    exact (pts_image A (a,d) G).trans (major _ _ nz dg)
  · refine (symmetric_bound T _ small).trans ?_
    rw [index_card]
    nlinarith only [Nat.zero_le (p^7)]
  · intro i j h fi fj
    simp only [B,mem_union,mem_filter,mem_univ,true_and,not_or] at h
    obtain ⟨ne,ti⟩ := ok i j h.1 fi
    have tj := (ok j i h.2 fj).2
    obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
    have u := tj a (Ne.symm ha)
    rw [← cut_reverse i j a ha] at u
    exact ⟨a,ha,(ti a ha).1,u.1,(ti a ha).2,u.2⟩

theorem geometry (c : ℕ) (b : SurfaceBound c) : Geometry (2*c+5) := by
  intro p inst A cap _ big _
  obtain ⟨D⟩ := selected c b A cap big
  exact ⟨D.data (by omega)⟩
theorem h2_surface (c : ℕ) (b : SurfaceBound c) :
  ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∀ A : Finset (Fin 4 → ZMod p),
    Green68.MeetsLinesInAtMost 2 A →
    (∀ G : MvPolynomial (Fin 4) (ZMod p), G ≠ 0 → G.totalDegree ≤ 3 →
      (A.filter fun y => MvPolynomial.eval y G = 0).card ^ 2 ≤ p ^ 2 * A.card) →
    ∃ (B : Finset (Fin 3 → ZMod p)) (φ : (Fin 3 → ZMod p) →ᵃ[ZMod p] (Fin 4 → ZMod p)),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2 * p * B.card ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3 := by
  exact h2_geometry _ (by omega) (geometry c b)
end Green68Select

namespace Green68Lines
open Finset Green68Field Green68Curve Green68Select Green68Section
variable {p : ℕ} [Fact p.Prime]

def step (x v : Point p) (t : ZMod p) : Point p := fun i => x i + t*v i

def line (x v : Point p) := univ.image (step x v)
def IsLine (L : Finset (Point p)) := ∃ x v, v ≠ (0 : Point p) ∧ L = line x v

theorem line_card (x v : Point p) (nz : v ≠ 0) : (line x v).card = p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have inj : Function.Injective (step x v) := by
    intro a b h
    exact mul_right_cancel₀ hi (add_left_cancel (congrFun h i))
  rw [line,card_image_of_injective _ inj,card_univ,ZMod.card]

theorem IsLine.size {L : Finset (Point p)} (h : IsLine L) : L.card = p := by
  obtain ⟨x,v,nz,rfl⟩ := h
  exact line_card x v nz

theorem base_mem (x v : Point p) : x ∈ line x v :=
  mem_image.mpr ⟨0,mem_univ _,by ext; simp [step]⟩

theorem end_mem (x y : Point p) : y ∈ line x (y-x) :=
  mem_image.mpr ⟨1,mem_univ _,by ext; simp [step]⟩

theorem IsLine.join {L : Finset (Point p)} (h : IsLine L) {x y}
    (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) : L = line x (y-x) := by
  refine Eq.symm (eq_of_subset_of_card_le ?_ (by
    rw [h.size,line_card _ _ (sub_ne_zero.mpr ne.symm)]))
  obtain ⟨z,v,_,rfl⟩ := h
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  intro q hq
  obtain ⟨t,_,rfl⟩ := mem_image.mp hq
  exact mem_image.mpr ⟨a+t*(b-a),mem_univ _,by ext; simp [step];ring⟩

theorem sz {n : ℕ} (F : MvPolynomial (Fin (n+1)) (ZMod p)) (nz : F ≠ 0)
    (d : F.totalDegree ≤ 3) :
    (univ.filter fun x => MvPolynomial.eval x F = 0).card ≤ 3*p^n := by
  have h := MvPolynomial.schwartz_zippel_totalDegree nz univ
  simp only [Fintype.piFinset_univ,card_univ,ZMod.card,pow_succ] at h
  have hp := (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc] at h
  have t := le_of_mul_le_mul_right h (by positivity)
  have t' : (univ.filter fun x => MvPolynomial.eval x F = 0).card ≤ F.totalDegree*p^n := by
    exact_mod_cast t
  exact t'.trans (Nat.mul_le_mul_right _ d)

open Polynomial
noncomputable def traceP (F : Three p) (x v : Point p) :=
  MvPolynomial.eval₂Hom C (fun j => C (x j) + X * C (v j)) F

theorem trace_degree (F : Three p) (x v : Point p) :
    (traceP F x v).natDegree ≤ F.totalDegree := by
  unfold traceP
  conv_lhs => rw [F.as_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  unfold Finsupp.prod Finsupp.sum
  refine (natDegree_prod_le _ _).trans (sum_le_sum ?_)
  intro i _
  have h : (C (x i) + X*C (v i)).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m i) h)

theorem at_step (F : Three p) (x v : Point p) (t : ZMod p) :
    eval t (traceP F x v) = MvPolynomial.eval (step x v t) F := by
  unfold traceP
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp only [map_add,eval_add,ha,hb]
  | mul_X a j h => simp only [map_mul,MvPolynomial.eval₂Hom_X',eval_mul,h,MvPolynomial.eval_X,eval_add,eval_C,eval_X,step]

theorem differential (F : Three p) :
    ∃ D : Point p → Point p →ₗ[ZMod p] ZMod p,
      ∀ x v t, eval t (derivative (traceP F x v)) = D (step x v t) v := by
  induction F using MvPolynomial.induction_on with
  | C r => exact ⟨fun _ => 0,by simp [traceP]⟩
  | add a b ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨fun x => A x + B x,?_⟩
    intro x v t
    have eq : traceP (a+b) x v = traceP a x v + traceP b x v := map_add _ _ _
    rw [eq,map_add,eval_add,hA,hB];rfl
  | mul_X a j ha =>
    obtain ⟨A,hA⟩ := ha
    refine ⟨fun x => x j • A x + MvPolynomial.eval x a • LinearMap.proj j,?_⟩
    intro x v t
    have eq : traceP (a*MvPolynomial.X j) x v =
        traceP a x v * (C (x j) + X*C (v j)) := by simp [traceP]
    rw [eq,derivative_mul,eval_add,eval_mul,eval_mul,hA,at_step]
    simp only [map_add,derivative_C,derivative_mul,derivative_X,mul_zero,add_zero,zero_add,one_mul,eval_add,eval_mul,eval_C,eval_X,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,step]
    ring

theorem double_root (P : Polynomial (ZMod p)) (a : ZMod p)
    (h : eval a P = 0) (hd : eval a (derivative P) = 0) : (X-C a)^2 ∣ P := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from h)
  rw [hq,derivative_mul,derivative_X_sub_C] at hd
  have t : q.IsRoot a := by simpa [IsRoot] using hd
  rw [hq,sq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr t)
end Green68Lines

namespace Green68Lines
open Finset Green68Field Green68Curve Green68Select Green68Section Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem cubic_two (P : Polynomial (ZMod p)) (d : P.natDegree ≤ 3)
    (z : eval 0 P = 0) (o : eval 1 P = 0)
    (dz : eval 0 (derivative P) = 0) (do' : eval 1 (derivative P) = 0) : P = 0 := by
  have cop : IsCoprime (X-C (0 : ZMod p)) (X-C (1 : ZMod p)) :=
    ⟨1,-1,by simp⟩
  have dv := cop.pow.mul_dvd (double_root P 0 z dz) (double_root P 1 o do')
  by_contra h
  have t := (natDegree_le_of_dvd dv h).trans d
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at t
  omega

variable (F : Three p) (D : Point p → Point p →ₗ[ZMod p] ZMod p)
def Diff : Prop :=
  ∀ x v t, eval t (derivative (traceP F x v)) = D (step x v t) v

noncomputable def zeros := univ.filter (fun x => MvPolynomial.eval x F = 0)

theorem singular_join (d : F.totalDegree ≤ 3) (hd : Diff F D) (x y : Point p)
    (hx : x ∈ zeros F) (hy : y ∈ zeros F) (dx : D x = 0) (dy : D y = 0) :
    line x (y-x) ⊆ zeros F := by
  have hz : step x (y-x) 0 = x := by ext; simp [step]
  have ho : step x (y-x) 1 = y := by ext; simp [step]
  have e := cubic_two (traceP F x (y-x)) ((trace_degree _ _ _).trans d)
    (by rw [at_step,hz];exact (mem_filter.mp hx).2)
    (by rw [at_step,ho];exact (mem_filter.mp hy).2)
    (by rw [hd _ _ _,hz,dx];rfl) (by rw [hd _ _ _,ho,dy];rfl)
  intro z h
  obtain ⟨t,_,rfl⟩ := mem_image.mp h
  exact mem_filter.mpr ⟨mem_univ _,by rw [← at_step,e,eval_zero]⟩

theorem tangent (big : 3 < p) (d : F.totalDegree ≤ 3) (hd : Diff F D)
    (x y : Point p) (h : line x (y-x) ⊆ zeros F) : D x (y-x) = 0 := by
  have e : traceP F x (y-x) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α := ZMod p))
    · intro t
      rw [at_step]
      exact (mem_filter.mp (h (mem_image.mpr ⟨t,mem_univ _,rfl⟩))).2
    · rw [ZMod.card]
      exact ((trace_degree _ _ _).trans d).trans_lt big
  have t := hd x (y-x) 0
  rw [e,map_zero,eval_zero,show step x (y-x) 0 = x by ext;simp [step]] at t
  exact t.symm
end Green68Lines

namespace Green68Lines
open Finset Green68Field Green68Curve Green68Select Green68Section MvPolynomial
variable {p : ℕ} [Fact p.Prime]

theorem unit_deg (F : Three p) (h : IsUnit F) : F.totalDegree = 0 := by
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp h
  have nz : g ≠ 0 := by intro e;rw [e,mul_zero] at hg;exact zero_ne_one hg
  have t := totalDegree_mul_of_isDomain h.ne_zero nz
  rw [hg,totalDegree_one] at t
  omega

theorem cut_nonzero (i j : Index p) (a : Fin 3) (ha : i.1 a ≠ j.1 a)
    (F : Three p) (h : Surface F) : cut i j a F ≠ 0 := by
  intro hz
  obtain ⟨G,e⟩ := cut_kernel i j a ha F hz
  have dg := height_diff i j (fun t => ha (congrFun t a))
  rcases h.2.1.isUnit_or_isUnit e with u|u
  · exact one_ne_zero (dg.2.symm.trans (unit_deg _ u))
  have b := h.2.2.1
  rw [e,totalDegree_mul_of_isDomain dg.1 u.ne_zero,dg.2,unit_deg _ u] at b
  omega

theorem plane_bound (F : Three p) (h : Surface F) (i : Index p) (ne : i.1 ≠ 0)
    (S : Finset (Point p)) (sub : S ⊆ zeros F)
    (plane : ∀ x ∈ S, eval x (height i) = 0) : S.card ≤ 3*p := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
  let j : Index p := (0,0)
  have hj : height j = 0 := by simp [height,j]
  have eq (x) (hx : x ∈ S) (P : Three p) :
      eval (x ∘ a.succAbove) (cut i j a P) = eval x P := by
    have t := map_dvd (eval x) (congr_cut i j a ha P)
    rw [map_sub,plane _ hx,hj,map_zero,sub_zero,zero_dvd_iff,map_sub,
      eval_rename,sub_eq_zero] at t
    exact t.symm
  have b := sz (n := 1) (cut i j a F) (cut_nonzero i j a ha F h)
    ((cut_deg _ _ _ _).trans h.2.2.2)
  rw [pow_one] at b
  refine le_trans ?_ b
  apply card_le_card_of_injOn (fun x => x ∘ a.succAbove)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(eq x hx F).trans (mem_filter.mp (sub hx)).2⟩
  · intro x hx y hy e
    funext k
    have t := (eq x hx (X k)).symm
    change x ∘ a.succAbove = y ∘ a.succAbove at e
    rw [e,eq y hy,eval_X,eval_X] at t
    exact t

def dot (u v : Point p) := ∑ j, u j * v j

theorem dot_rep (D : Point p →ₗ[ZMod p] ZMod p) :
    ∃ u : Point p, ∀ v, dot u v = D v := by
  let B := Pi.basisFun (ZMod p) (Fin 3)
  refine ⟨fun j => D (B j),?_⟩
  intro v
  have t := congrArg D (B.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul,B,Pi.basisFun_repr] at t
  simpa only [dot,B,mul_comm] using t

theorem common_normal (v w : Point p) :
    ∃ u : Point p, u ≠ 0 ∧ dot u v = 0 ∧ dot u w = 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u : Point p => (dot u v,dot u w)) (by
      simp [Point,ZMod.card]
      nlinarith [Nat.mul_lt_mul_of_pos_left hp (show 0 < p^2 by positivity)])
  have d (x : Point p) : dot (a-b) x = dot a x - dot b x := by
    simp [dot,sub_mul,sum_sub_distrib]
  exact ⟨a-b,sub_ne_zero.mpr ne,by rw [d,sub_eq_zero];exact congrArg Prod.fst eq,
    by rw [d,sub_eq_zero];exact congrArg Prod.snd eq⟩
end Green68Lines

namespace Green68Lines
open Finset Green68Field Green68Curve Green68Select Green68Section MvPolynomial
variable {p : ℕ} [Fact p.Prime]

def Flat (u : Point p) (r : ZMod p) (L : Finset (Point p)) :=
  ∀ x ∈ L, dot u x = r

theorem dot_step (u x v : Point p) (t : ZMod p) :
    dot u (step x v t) = dot u x + t*dot u v := by
  simp only [dot,step,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

theorem dot_sub (u x y : Point p) : dot u (x-y) = dot u x-dot u y := by
  simp [dot,mul_sub,sum_sub_distrib]

theorem flat_join {u x y : Point p} {r : ZMod p} (hx : dot u x = r) (hy : dot u y = r) :
    Flat u r (line x (y-x)) := by
  intro z hz
  obtain ⟨t,_,rfl⟩ := mem_image.mp hz
  rw [dot_step,dot_sub,hx,hy,sub_self,mul_zero,add_zero]

theorem fan (big : 11 ≤ p) (F : Three p) (h : Surface F)
    (u x : Point p) (nu : u ≠ 0) (r : ZMod p) (T : Finset (Finset (Point p)))
    (ht : ∀ L ∈ T, IsLine L ∧ L ⊆ zeros F ∧ x ∈ L ∧ Flat u r L) : T.card ≤ 4 := by
  let f := fun L : Finset (Point p) => L.erase x
  have dis : (T : Set (Finset (Point p))).PairwiseDisjoint f := by
    intro L hl M hm ne
    apply disjoint_left.mpr
    intro y hy h'y
    have a := ht L hl
    have b := ht M hm
    obtain ⟨n,l⟩ := mem_erase.mp hy
    exact ne ((a.1.join l a.2.2.1 n).trans
      (b.1.join (mem_of_mem_erase h'y) b.2.2.1 n).symm)
  have bound : (T.biUnion f).card ≤ 3*p := by
    apply plane_bound F h (u,-r) nu
    · intro y hy
      obtain ⟨L,hl,l⟩ := mem_biUnion.mp hy
      exact (ht L hl).2.1 (mem_of_mem_erase l)
    · intro y hy
      obtain ⟨L,hl,l⟩ := mem_biUnion.mp hy
      have eq := (ht L hl).2.2.2 y (mem_of_mem_erase l)
      simp only [height,map_add,eval_C,map_sum,map_mul,eval_X]
      exact neg_add_eq_zero.mpr eq.symm
  have eq : (T.biUnion f).card = T.card*(p-1) := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _L ∈ T, (p-1) := by
        apply sum_congr rfl
        intro L hl
        exact (card_erase_of_mem (ht L hl).2.2.1).trans (by rw [(ht L hl).1.size])
      _ = _ := by simp
  rw [eq] at bound
  by_contra! e
  have b := Nat.mul_le_mul_right (p-1) (show 5 ≤ T.card from e)
  omega

theorem smooth_fan (big : 11 ≤ p) (F : Three p) (h : Surface F)
    (D : Point p → Point p →ₗ[ZMod p] ZMod p) (hd : Diff F D)
    (x : Point p) (nz : D x ≠ 0) (T : Finset (Finset (Point p)))
    (ht : ∀ L ∈ T, IsLine L ∧ L ⊆ zeros F ∧ x ∈ L) : T.card ≤ 4 := by
  obtain ⟨u,rep⟩ := dot_rep (D x)
  have nu : u ≠ 0 := by
    intro e
    apply nz
    apply LinearMap.ext;intro v
    rw [← rep,e]; simp [dot]
  apply fan big F h u x nu (dot u x) T
  intro L hl
  obtain ⟨lineL,sub,hx⟩ := ht L hl
  refine ⟨lineL,sub,hx,?_⟩
  intro y hy
  by_cases n : x = y
  · rw [n]
  rw [rep,rep,← sub_eq_zero,← map_sub]
  apply tangent F D (by omega) h.2.2.2 hd x y
  rwa [← lineL.join hx hy n]

theorem spanning {L : Finset (Point p)} (h : IsLine L) (x : Point p) (hx : x ∈ L) :
    ∃ v, L = line x v := by
  obtain ⟨y,v,n,rfl⟩ := h
  obtain ⟨s,_,rfl⟩ := mem_image.mp hx
  refine ⟨v,eq_of_subset_of_card_le ?_ (by rw [line_card _ _ n,line_card _ _ n])⟩
  intro z hz
  obtain ⟨t,_,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨t-s,mem_univ _,by ext;simp [step];ring⟩

theorem two_flat (L M : Finset (Point p)) (l : IsLine L) (m : IsLine M)
    (x : Point p) (hx : x ∈ L) (hx' : x ∈ M) :
    ∃ u : Point p, u ≠ 0 ∧ Flat u (dot u x) L ∧ Flat u (dot u x) M := by
  obtain ⟨v,rfl⟩ := spanning l x hx
  obtain ⟨w,rfl⟩ := spanning m x hx'
  obtain ⟨u,ne,a,b⟩ := common_normal v w
  refine ⟨u,ne,?_,?_⟩
  · intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    simp [dot_step,a]
  · intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    simp [dot_step,b]
end Green68Lines

namespace Green68Lines
open Finset Green68Field Green68Curve Green68Select Green68Section MvPolynomial
variable {p : ℕ} [Fact p.Prime]
variable (D : Point p → Point p →ₗ[ZMod p] ZMod p)

open Classical in
noncomputable def sing (L : Finset (Point p)) := L.filter fun x => D x = 0

theorem singular_fan (big : 11 ≤ p) (F : Three p) (sf : Surface F) (hd : Diff F D)
    (L : Finset (Point p)) (l : IsLine L) (sub : L ⊆ zeros F)
    (u : Point p) (nu : u ≠ 0) (r : ZMod p) (pl : Flat u r L)
    (y : Point p) (hy : y ∈ zeros F) (dy : D y = 0) (out : y ∉ L)
    (py : dot u y = r) : (sing D L).card ≤ 4 := by
  classical
  let f := fun z => line y (z-y)
  have no (z) (hz : z ∈ sing D L) : z ≠ y :=
    fun e => out (e ▸ (mem_filter.mp hz).1)
  have inj : Set.InjOn f (sing D L : Set (Point p)) := by
    intro a ha b hb e
    by_contra n
    have t : IsLine (f a) := ⟨y,a-y,sub_ne_zero.mpr (no a ha),rfl⟩
    have bm : b ∈ f a := by rw [e];exact end_mem _ _
    have eq : f a = L :=
      (t.join (end_mem y a) bm n).trans
        (l.join (mem_filter.mp ha).1 (mem_filter.mp hb).1 n).symm
    exact out (eq ▸ (show y ∈ f a from base_mem _ _))
  rw [← card_image_of_injOn inj]
  apply fan big F sf u y nu r
  intro M hm
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  obtain ⟨h,d⟩ := mem_filter.mp hz
  exact ⟨⟨_,_,sub_ne_zero.mpr (no z hz),rfl⟩,
    singular_join F D sf.2.2.2 hd y z hy (sub h) dy d,base_mem _ _,flat_join py (pl _ h)⟩

theorem heavy_unique (big : 11 ≤ p) (F : Three p) (sf : Surface F) (hd : Diff F D)
    (L M : Finset (Point p)) (l : IsLine L) (m : IsLine M)
    (ls : L ⊆ zeros F) (ms : M ⊆ zeros F)
    (lh : 4 < (sing D L).card) (mh : 4 < (sing D M).card)
    (x : Point p) (hx : x ∈ L) (hx' : x ∈ M) : L = M := by
  classical
  obtain ⟨u,n,lp,mp⟩ := two_flat L M l m x hx hx'
  have sub : sing D M ⊆ L := by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    by_contra out
    exact (not_le.mpr lh) (singular_fan D big F sf hd L l ls u n _ lp y (ms a) b out (mp y a))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((sing D M).erase x).card by
    rw [card_erase_eq_ite];split <;> omega)
  obtain ⟨ne,h⟩ := mem_erase.mp hy
  exact (l.join (sub h) hx ne).trans (m.join (mem_filter.mp h).1 hx' ne).symm

theorem count_lines (big : 11 ≤ p) (F : Three p) (sf : Surface F)
    (T : Finset (Finset (Point p))) (ht : ∀ L ∈ T, IsLine L ∧ L ⊆ zeros F) :
    T.card ≤ 30*p := by
  classical
  obtain ⟨D,hd⟩ := differential F
  let flagged := fun (L : Finset (Point p)) (x : Point p) =>
    x ∈ L ∧ (D x ≠ 0 ∨ 4 < (sing D L).card)
  have low (L) (hl : L ∈ T) : p ≤ 4 + ((zeros F).filter (flagged L)).card := by
    have sub := (ht L hl).2
    have sz := (ht L hl).1.size
    by_cases heavy : 4 < (sing D L).card
    · have e : L ⊆ (zeros F).filter (flagged L) := fun x hx =>
        mem_filter.mpr ⟨sub hx,hx,.inr heavy⟩
      have := card_le_card e
      omega
    have e : L ⊆ sing D L ∪ (zeros F).filter (flagged L) := by
      intro x hx
      by_cases z : D x = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,z⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨sub hx,hx,.inl z⟩)
    have := (card_le_card e).trans (card_union_le _ _)
    omega
  have high (x : Point p) : (T.filter fun L => flagged L x).card ≤ 4 := by
    by_cases z : D x = 0
    · refine le_trans (b := 1) (card_le_one.mpr ?_) (by decide)
      intro L hl M hm
      obtain ⟨l,a,h⟩ := mem_filter.mp hl
      obtain ⟨m,b,k⟩ := mem_filter.mp hm
      exact heavy_unique D big F sf hd L M (ht L l).1 (ht M m).1 (ht L l).2
        (ht M m).2 (h.resolve_left (not_not.mpr z)) (k.resolve_left (not_not.mpr z)) x a b
    apply smooth_fan big F sf D hd x z
    intro L hl
    obtain ⟨l,a,_⟩ := mem_filter.mp hl
    exact ⟨(ht L l).1,(ht L l).2,a⟩
  have h1 := sum_le_sum low
  have h2 := sum_le_sum (s := zeros F) (fun x _ => high x)
  rw [sum_add_distrib] at h1
  simp only [sum_const,smul_eq_mul,card_filter] at h1 h2
  rw [sum_comm] at h2
  have h3 : (zeros F).card ≤ 3*p^2 := sz F sf.1 sf.2.2.2
  apply le_of_mul_le_mul_right _ (show 0 < p by omega)
  nlinarith only [h1,h2,h3,Nat.mul_le_mul_left T.card big]
end Green68Lines

namespace Green68Finish
open Finset MvPolynomial Green68Field Green68Curve Green68Select Green68Section Green68Lines
variable {p : ℕ} [Fact p.Prime]

theorem two_zeros (L : Two p) (deg : L.totalDegree = 1) :
    ∃ x y : Pt (ZMod p), x ≠ y ∧ eval x L = 0 ∧ eval y L = 0 := by
  classical
  let f := fun x : Pt (ZMod p) => eval x L
  let S := fun c : ZMod p => univ.filter fun x => f x = c
  have hp := (Fact.out : p.Prime).pos
  have b (c : ZMod p) : (S c).card ≤ p := by
    have n : L-C c ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,totalDegree_C] at deg
      contradiction
    have h := schwartz_zippel_totalDegree n univ
    simp only [Fintype.piFinset_univ,card_univ,ZMod.card,map_sub,eval_C,sub_eq_zero,sq] at h
    have ht : (S c).card ≤ (L-C c).totalDegree * p := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc] at h
      have t := le_of_mul_le_mul_right h (by positivity)
      unfold S f
      exact_mod_cast t
    have d := (totalDegree_sub L (C c)).trans (show max L.totalDegree (C c : Two p).totalDegree ≤ 1 by
      rw [deg,totalDegree_C];decide)
    exact ht.trans (by simpa using Nat.mul_le_mul_right p d)
  have h0 : p ≤ (S 0).card := by
    by_contra! h
    have t := sum_lt_sum (s := univ) (fun c _ => b c) ⟨0,mem_univ _,h⟩
    have eq := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
      (fun _ _ => mem_univ _)
    unfold S at t
    rw [← eq] at t
    simp [Pt,ZMod.card,sq] at t
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp ((Fact.out : p.Prime).one_lt.trans_le h0)
  exact ⟨x,y,n,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩

theorem affine_eval (P : Three p) (deg : P.totalDegree ≤ 1) (x y : Point p) (t : ZMod p) :
    eval (step x (y-x) t) P = eval x P + t*(eval y P-eval x P) := by
  obtain ⟨i,rfl⟩ := affine_form P deg
  have e (z : Point p) : eval z (height i) = i.2 + dot i.1 z := by simp [height,dot]
  rw [e,e,e,dot_step,dot_sub];ring

noncomputable def extendPt (i j : Index p) (a : Fin 3) (z : Pt (ZMod p)) :
    Point p := fun k => eval z (vars i j a k)

theorem extend_eval (i j : Index p) (a : Fin 3) (z : Pt (ZMod p)) (P : Three p) :
    eval (extendPt i j a z) P = eval z (cut i j a P) := by
  have eq : eval (extendPt i j a z) = (eval z).comp (cut i j a) := by
    apply MvPolynomial.ringHom_ext
    · intro r;simp [cut]
    · intro k;simp [cut,extendPt]
  exact DFunLike.congr_fun eq P

theorem bad_line (F : Three p) (i j : Index p) (a : Fin 3) (ha : i.1 a ≠ j.1 a)
    (L : Two p) (deg : L.totalDegree = 1) (div : L ∣ cut i j a F) :
    ∃ M : Finset (Point p), IsLine M ∧ M ⊆ zeros F ∧
      ∀ x ∈ M, eval x (height i) = eval x (height j) := by
  obtain ⟨s,t,n,hs,ht⟩ := two_zeros L deg
  let x := extendPt i j a s
  let y := extendPt i j a t
  have ne : y ≠ x := by
    intro e
    apply n
    funext k
    simpa [x,y,extendPt,Green68Curve.vars] using (congrFun e (a.succAbove k)).symm
  let R : Three p := rename a.succAbove L
  have rd := (totalDegree_rename_le a.succAbove L).trans deg.le
  have eq (w) (h : w ∈ line x (y-x)) :
      eval w (height i) = eval w (height j) ∧ eval w R = 0 := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    rw [affine_eval _ (height_deg i),affine_eval _ (height_deg j),affine_eval R rd]
    simp only [x,y,extend_eval,cut_eq i j a ha,R,cut_lift,hs,ht]
    simp
  refine ⟨line x (y-x),⟨_,_,ne |> sub_ne_zero.mpr,rfl⟩,?_,fun w h => (eq w h).1⟩
  intro w hw
  obtain ⟨e,g⟩ := eq w hw
  have u := map_dvd (eval w) (congr_cut i j a ha F)
  rw [map_sub,e,sub_self,zero_dvd_iff,map_sub,sub_eq_zero] at u
  have v := map_dvd (eval w) (map_dvd (rename a.succAbove) div)
  change eval w R ∣ _ at v
  rw [g,zero_dvd_iff] at v
  exact mem_filter.mpr ⟨mem_univ _,u.trans v⟩
end Green68Finish

namespace Green68Finish
open Finset MvPolynomial Green68Field Green68Curve Green68Select Green68Section Green68Lines
variable {p : ℕ} [Fact p.Prime]

noncomputable def partners (i : Index p) (L : Finset (Point p)) :=
  univ.filter fun j : Index p => ∀ x ∈ L, eval x (height i) = eval x (height j)

theorem partner_count (i : Index p) (L : Finset (Point p)) (l : IsLine L) :
    (partners i L).card ≤ p^2 := by
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp (l.size.symm ▸ (Fact.out : p.Prime).one_lt : 1 < L.card)
  let z := graph i.1 i.2
  have e (j) (hj : j ∈ partners i L) (t) (ht : t ∈ L) : level j.1 (z t) = j.2 := by
    apply (height_eval j (z t)).mp
    have eq := (mem_filter.mp hj).2 t ht
    have back : tail3 (z t) = t := by ext;simp [z,tail3,graph]
    rw [back,← eq]
    simp [height,z,graph]
  refine le_trans ?_ (collision (z x) (z y) (fun h => n (graph_inj _ _ h)))
  apply card_le_card_of_injOn Prod.fst
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(e j hj x hx).trans (e j hj y hy).symm⟩
  · intro j hj k hk eq
    refine Prod.ext eq ?_
    rw [← e j hj x hx,← e k hk x hx,eq]

theorem surface_bound : SurfaceBound 31 := by
  classical
  intro p inst i F sf
  by_cases big : 11 ≤ p
  · let T := univ.filter fun L : Finset (Point p) => IsLine L ∧ L ⊆ zeros F
    have t (L) (hl : L ∈ T) := (mem_filter.mp hl).2
    have count := count_lines big F sf T t
    let P := univ.filter fun j : Index p => j.1 = i.1
    refine ⟨P ∪ T.biUnion (partners i),?_,?_⟩
    · have pair : (T.biUnion (partners i)).card ≤ 30*p*p^2 := by
        refine card_biUnion_le.trans ?_
        have b := sum_le_sum (s := T) (fun L hl => partner_count i L (t L hl).1)
        rw [sum_const,smul_eq_mul] at b
        exact b.trans (Nat.mul_le_mul_right _ count)
      refine (card_union_le _ _).trans ((Nat.add_le_add (parallel_count i) pair).trans ?_)
      have m : p ≤ p^3 := by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show 1 ≤ 3 by decide)
      nlinarith only [m]
    · intro j hj
      refine ⟨fun e => hj (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e.symm⟩)),?_⟩
      intro a ha
      refine ⟨cut_nonzero i j a ha F sf,?_⟩
      intro L div deg
      obtain ⟨M,l,s,h⟩ := bad_line F i j a ha L deg div
      exact hj (mem_union_right _ (mem_biUnion.mpr
        ⟨M,mem_filter.mpr ⟨mem_univ _,l,s⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
  · refine ⟨univ,?_,by simp⟩
    rw [card_univ,index_card,show p^4 = p*p^3 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
theorem result :
  ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∀ A : Finset (Fin 4 → ZMod p),
    Green68.MeetsLinesInAtMost 2 A →
    (∀ G : MvPolynomial (Fin 4) (ZMod p), G ≠ 0 → G.totalDegree ≤ 3 →
      (A.filter fun y => MvPolynomial.eval y G = 0).card ^ 2 ≤ p ^ 2 * A.card) →
    ∃ (B : Finset (Fin 3 → ZMod p)) (φ : (Fin 3 → ZMod p) →ᵃ[ZMod p] (Fin 4 → ZMod p)),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2 * p * B.card ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3 := by
  exact h2_surface 31 surface_bound

end Green68Finish

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R2.H2 := by
  exact Green68Finish.result
