import OMAStatements.S_mo_92307
import Mathlib
-- Credit: @pankajarm

namespace OMA.X92307
open OMA.S_mo_92307

lemma k_add_zero (k : FieldCharNe3) (a : k.Carrier) : k.add a k.zero = a :=
  (k.add_comm a k.zero).trans (k.zero_add a)

lemma k_mul_zero (k : FieldCharNe3) (c : k.Carrier) : k.mul c k.zero = k.zero := by
  have h1 : k.add (k.mul c k.zero) (k.mul c k.zero) = k.mul c k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have h2 := congrArg (k.add (k.neg (k.mul c k.zero))) h1
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
  exact h2

abbrev kRing (k : FieldCharNe3) : CommRing k.Carrier :=
  letI : Zero k.Carrier := ⟨k.zero⟩
  letI : One k.Carrier := ⟨k.one⟩
  letI : Add k.Carrier := ⟨k.add⟩
  letI : Neg k.Carrier := ⟨k.neg⟩
  letI : Mul k.Carrier := ⟨k.mul⟩
  { add_assoc := k.add_assoc
    zero_add := k.zero_add
    add_zero := k_add_zero k
    add_comm := k.add_comm
    neg_add_cancel := k.add_left_neg
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc := k.mul_assoc
    one_mul := k.one_mul
    mul_one := fun a => (k.mul_comm a k.one).trans (k.one_mul a)
    left_distrib := k.left_distrib
    right_distrib := fun a b c => by
      change k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c)
      rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]
    zero_mul := fun a => (k.mul_comm k.zero a).trans (k_mul_zero k a)
    mul_zero := k_mul_zero k
    mul_comm := k.mul_comm }

section
variable (k : FieldCharNe3)

lemma kIsField : @IsField k.Carrier (kRing k).toSemiring := by
  letI := kRing k
  exact ⟨⟨k.zero, k.one, k.zero_ne_one⟩, k.mul_comm, fun {a} ha => ⟨k.inv a, k.mul_inv_cancel a ha⟩⟩

noncomputable instance kFieldInst : Field k.Carrier := @IsField.toField _ (kRing k).toRing (kIsField k)

lemma kadd (a b : k.Carrier) : k.add a b = a + b := rfl
lemma kmul (a b : k.Carrier) : k.mul a b = a * b := rfl
lemma kneg (a : k.Carrier) : k.neg a = -a := rfl
lemma kzero : k.zero = 0 := rfl
lemma kone : k.one = 1 := rfl
lemma kthree : fieldThree k = 3 := by
  simp only [fieldThree, kadd, kone]; norm_num
lemma three_ne : (3 : k.Carrier) ≠ 0 := by
  rw [← kthree]; exact k.three_ne_zero
lemma kinv3 : k.inv (fieldThree k) = (3 : k.Carrier)⁻¹ := by
  have h : k.mul (fieldThree k) (k.inv (fieldThree k)) = k.one := k.mul_inv_cancel _ k.three_ne_zero
  rw [kmul, kone, kthree] at h
  rw [kthree]; exact (inv_eq_of_mul_eq_one_right h).symm

lemma kinv3' : k.inv (3 : k.Carrier) = (3 : k.Carrier)⁻¹ := by
  have := kinv3 k; rw [kthree] at this; exact this

lemma finSum_eq {n : ℕ} (f : Fin n → k.Carrier) : fieldFinSum k f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fieldFinSum, kadd, ih, Fin.sum_univ_castSucc]
    rfl

end

section TP
variable {k : FieldCharNe3}

lemma applyFactor_eq {c : ℕ} (M : Fin 2 → Fin 2 → k.Carrier) (idx : Fin c) (α : StateSpace k c)
    (t : Fin c → Fin 2) : applyFactor k M idx α t =
      ∑ a : Fin 2, M (t idx) a * α (fun x => if x = idx then a else t x) := by
  simp only [applyFactor, finSum_eq, kmul]

lemma prefix_formula {c : ℕ} (M : Fin 2 → Fin 2 → k.Carrier) (m : ℕ) (hm : m ≤ c)
    (α : StateSpace k c) (t : Fin c → Fin 2) :
    tensorPowerPrefix k M m hm α t =
      ∑ s : Fin c → Fin 2, if (∀ x : Fin c, m ≤ x.val → s x = t x) then
        (∏ x ∈ Finset.univ.filter (fun x : Fin c => x.val < m), M (t x) (s x)) * α s else 0 := by
  induction m generalizing t with
  | zero =>
    simp only [tensorPowerPrefix, Nat.zero_le, true_implies, Nat.not_lt_zero]
    simp only [Finset.filter_false, Finset.prod_empty, one_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (funext h)
    · simp
  | succ m ih =>
    simp only [tensorPowerPrefix]
    rw [applyFactor_eq]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    have hidx : (⟨m, hm⟩ : Fin c) = ⟨m, hm⟩ := rfl
    by_cases hG : ∀ x : Fin c, m + 1 ≤ x.val → s x = t x
    · rw [if_pos hG, Finset.sum_eq_single (s ⟨m, hm⟩)]
      · rw [if_pos]
        · have e1 : ∏ x ∈ Finset.univ.filter (fun x : Fin c => x.val < m),
              M (if x = ⟨m, hm⟩ then s ⟨m, hm⟩ else t x) (s x) =
              ∏ x ∈ Finset.univ.filter (fun x : Fin c => x.val < m), M (t x) (s x) := by
            apply Finset.prod_congr rfl
            intro x hx
            simp only [Finset.mem_filter] at hx
            rw [if_neg (by intro h; rw [h] at hx; simp at hx)]
          have e2 : Finset.univ.filter (fun x : Fin c => x.val < m + 1) =
              insert ⟨m, hm⟩ (Finset.univ.filter (fun x : Fin c => x.val < m)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; by_cases h' : x.val = m
              · left; exact Fin.ext h'
              · right; omega
            · rintro (h | h)
              · rw [h]; simp
              · omega
          rw [e1, e2, Finset.prod_insert (by simp)]
          ring
        · intro x hx
          by_cases h : x = ⟨m, hm⟩
          · rw [if_pos h, h]
          · rw [if_neg h]; apply hG; have : x.val ≠ m := fun e => h (Fin.ext e); omega
      · intro a _ ha
        rw [if_neg]; · ring
        intro h; apply ha; have := h ⟨m, hm⟩ le_rfl; rw [if_pos rfl] at this; exact this.symm
      · simp
    · rw [if_neg hG]
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg]; · ring
      intro h; apply hG; intro x hx
      have := h x (by omega)
      rw [if_neg (by intro e; rw [e] at hx; simp at hx)] at this
      exact this

lemma tp_formula {c : ℕ} (M : Fin 2 → Fin 2 → k.Carrier) (α : StateSpace k c) (t : Fin c → Fin 2) :
    tensorPower k c M α t = ∑ s : Fin c → Fin 2, (∏ x, M (t x) (s x)) * α s := by
  rw [tensorPower, prefix_formula]
  apply Finset.sum_congr rfl
  intro s _
  rw [if_pos (fun x hx => absurd x.isLt (by omega))]
  congr 2
  ext x; simp

lemma tp_formula' {c : ℕ} (M : Fin 2 → Fin 2 → k.Carrier) (α : (Fin c → Fin 2) → k.Carrier)
    (t : Fin c → Fin 2) :
    tensorPower k c M α t = ∑ s : Fin c → Fin 2, (∏ x, M (t x) (s x)) * α s := tp_formula M α t

end TP

section Nat
variable {k : FieldCharNe3}

lemma tp_comp {c : ℕ} (M N : Fin 2 → Fin 2 → k.Carrier)
    (hMN : ∀ a c, ∑ b, N a b * M b c = if a = c then 1 else 0) (α : StateSpace k c) :
    tensorPower k c N (tensorPower k c M α) = α := by
  funext t
  rw [tp_formula]
  simp_rw [tp_formula, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ r : Fin c → Fin 2, ∑ s : Fin c → Fin 2, (∏ x, N (t x) (s x)) * ((∏ x, M (s x) (r x)) * α r)
      = (if t = r then 1 else 0) * α r := by
    intro r
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ,
      ← Finset.prod_univ_sum (fun _ => Finset.univ) (fun i b => N (t i) b * M b (r i))]
    simp_rw [hMN]
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h; funext x; exact h x (Finset.mem_univ _)
    · intro h x _; rw [h]
  simp_rw [key]
  simp only [ite_mul, one_mul, zero_mul]
  exact (Finset.sum_ite_eq Finset.univ t (α : (Fin c → Fin 2) → k.Carrier)).trans (by simp)

variable {c1 c2 : ℕ}

lemma lift_eq_iff (e : MergeData c1 c2) (s : Fin c1 → Fin 2) (t' : Fin c2 → Fin 2) (a b : Fin 2) :
    s = mergeLift e t' a b ↔ (a = s e.i1 ∧ b = s e.i2 ∧ ∀ y, y ≠ e.j → t' y = s (e.other y)) := by
  constructor
  · rintro rfl
    refine ⟨by simp [mergeLift], by simp [mergeLift, Ne.symm e.hneq], fun y hy => ?_⟩
    simp [mergeLift, e.other_ne_i1 y hy, e.other_ne_i2 y hy, e.proj_other y hy]
  · rintro ⟨ha, hb, h⟩
    funext x
    unfold mergeLift
    by_cases h1 : x = e.i1
    · rw [if_pos h1, h1, ha]
    · rw [if_neg h1]
      by_cases h2 : x = e.i2
      · rw [if_pos h2, h2, hb]
      · rw [if_neg h2, h _ (e.other_proj x h1 h2).1, (e.other_proj x h1 h2).2]

lemma prod_split (e : MergeData c1 c2) (f : Fin c1 → k.Carrier) :
    ∏ x, f x = f e.i1 * f e.i2 * ∏ x ∈ (Finset.univ.erase e.i1).erase e.i2, f x := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ e.i1),
    ← Finset.mul_prod_erase (Finset.univ.erase e.i1) f
      (Finset.mem_erase.2 ⟨Ne.symm e.hneq, Finset.mem_univ _⟩), mul_assoc]

lemma prod_reindex (e : MergeData c1 c2) (f : Fin c1 → k.Carrier) :
    ∏ x ∈ (Finset.univ.erase e.i1).erase e.i2, f x = ∏ y ∈ Finset.univ.erase e.j, f (e.other y) := by
  apply Finset.prod_nbij' e.proj e.other
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact (e.other_proj x hx.2 hx.1).1
  · intro y hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨e.other_ne_i2 y hy, e.other_ne_i1 y hy⟩
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    exact (e.other_proj x hx.2 hx.1).2
  · intro y hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
    exact e.proj_other y hy
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    rw [(e.other_proj x hx.2 hx.1).2]

lemma sum_update {c : ℕ} (u : Fin c → Fin 2) (j : Fin c) (F : (Fin c → Fin 2) → k.Carrier) :
    ∑ t' : Fin c → Fin 2, (if ∀ y, y ≠ j → t' y = u y then F t' else 0) =
      ∑ r : Fin 2, F (fun y => if y = j then r else u y) := by
  have : ∀ r : Fin 2, F (fun y => if y = j then r else u y) =
      ∑ t' : Fin c → Fin 2, if t' = (fun y => if y = j then r else u y) then F t' else 0 := by
    intro r; rw [Finset.sum_ite_eq']; simp
  simp_rw [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t' _
  by_cases h : ∀ y, y ≠ j → t' y = u y
  · rw [if_pos h, Finset.sum_eq_single (t' j)]
    · rw [if_pos]; funext y; by_cases hy : y = j
      · rw [if_pos hy, hy]
      · rw [if_neg hy, h y hy]
    · intro r _ hr; rw [if_neg]; intro e; apply hr; rw [e]; simp
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg]; intro e; apply h; intro y hy; rw [e]; simp [hy]

lemma sum_mergeLift (e : MergeData c1 c2) (s : Fin c2 → Fin 2) (F : (Fin c1 → Fin 2) → k.Carrier) :
    ∑ t' : Fin c1 → Fin 2, (if ∀ y, y ≠ e.j → s y = t' (e.other y) then F t' else 0) =
      ∑ a : Fin 2, ∑ b : Fin 2, F (mergeLift e s a b) := by
  have : ∀ a b : Fin 2, F (mergeLift e s a b) =
      ∑ t' : Fin c1 → Fin 2, if t' = mergeLift e s a b then F t' else 0 := by
    intro a b; rw [Finset.sum_ite_eq']; simp
  symm
  simp_rw [this]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t' _
  simp_rw [lift_eq_iff]
  by_cases h : ∀ y, y ≠ e.j → s y = t' (e.other y)
  · rw [if_pos h, Finset.sum_eq_single (t' e.i1)]
    · rw [Finset.sum_eq_single (t' e.i2)]
      · rw [if_pos ⟨rfl, rfl, h⟩]
      · intro b _ hb; rw [if_neg]; rintro ⟨_, h2, _⟩; exact hb h2
      · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro a _; rw [if_neg]; rintro ⟨h2, _, _⟩; exact hb h2
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
    rw [if_neg]; rintro ⟨_, _, h3⟩; exact h h3

lemma lift_collapse (e : MergeData c1 c2) (s : Fin c1 → Fin 2) (t' : Fin c2 → Fin 2)
    (G : Fin 2 → Fin 2 → k.Carrier) :
    ∑ a : Fin 2, ∑ b : Fin 2, (if s = mergeLift e t' a b then G a b else 0) =
      if (∀ y, y ≠ e.j → t' y = s (e.other y)) then G (s e.i1) (s e.i2) else 0 := by
  simp_rw [lift_eq_iff]
  by_cases h : ∀ y, y ≠ e.j → t' y = s (e.other y)
  · rw [if_pos h, Finset.sum_eq_single (s e.i1)]
    · rw [Finset.sum_eq_single (s e.i2)]
      · rw [if_pos ⟨rfl, rfl, h⟩]
      · intro b _ hb; rw [if_neg]; rintro ⟨_, h2, _⟩; exact hb h2
      · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro a _; rw [if_neg]; rintro ⟨h2, _, _⟩; exact hb h2
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
    rw [if_neg]; rintro ⟨_, _, h3⟩; exact h h3

lemma lift_other (e : MergeData c1 c2) (t : Fin c2 → Fin 2) (a b : Fin 2) (y : Fin c2) (hy : y ≠ e.j) :
    mergeLift e t a b (e.other y) = t y := by
  simp [mergeLift, e.other_ne_i1 y hy, e.other_ne_i2 y hy, e.proj_other y hy]

lemma lift_i1 (e : MergeData c1 c2) (t : Fin c2 → Fin 2) (a b : Fin 2) : mergeLift e t a b e.i1 = a := by
  simp [mergeLift]

lemma lift_i2 (e : MergeData c1 c2) (t : Fin c2 → Fin 2) (a b : Fin 2) : mergeLift e t a b e.i2 = b := by
  simp [mergeLift, Ne.symm e.hneq]

lemma prod_lift (e : MergeData c1 c2) (M : Fin 2 → Fin 2 → k.Carrier) (t : Fin c2 → Fin 2) (a b : Fin 2)
    (s : Fin c1 → Fin 2) :
    ∏ x, M (mergeLift e t a b x) (s x) =
      M a (s e.i1) * M b (s e.i2) * ∏ y ∈ Finset.univ.erase e.j, M (t y) (s (e.other y)) := by
  rw [prod_split e, prod_reindex e, lift_i1, lift_i2]
  congr 1
  apply Finset.prod_congr rfl
  intro y hy
  rw [lift_other e t a b y (Finset.ne_of_mem_erase hy)]

lemma prod_lift' (e : MergeData c1 c2) (M : Fin 2 → Fin 2 → k.Carrier) (t : Fin c1 → Fin 2) (a b : Fin 2)
    (s : Fin c2 → Fin 2) :
    ∏ x, M (t x) (mergeLift e s a b x) =
      M (t e.i1) a * M (t e.i2) b * ∏ y ∈ Finset.univ.erase e.j, M (t (e.other y)) (s y) := by
  rw [prod_split e, prod_reindex e, lift_i1, lift_i2]
  congr 1
  apply Finset.prod_congr rfl
  intro y hy
  rw [lift_other e s a b y (Finset.ne_of_mem_erase hy)]

lemma prod_upd {c : ℕ} (M : Fin 2 → Fin 2 → k.Carrier) (t u : Fin c → Fin 2) (j : Fin c) (r : Fin 2) :
    ∏ y, M (t y) (if y = j then r else u y) = M (t j) r * ∏ y ∈ Finset.univ.erase j, M (t y) (u y) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro y hy
  rw [if_neg (Finset.ne_of_mem_erase hy)]

lemma delta_sum {c : ℕ} (β : (Fin c → Fin 2) → k.Carrier) (x : Fin c → Fin 2) :
    β x = ∑ s : Fin c → Fin 2, if s = x then β s else 0 := by
  rw [Finset.sum_ite_eq']; simp

lemma merge_core (e : MergeData c1 c2) (M : Fin 2 → Fin 2 → k.Carrier) (m1 m2 : Fin 2 → Fin 2 → Fin 2 → k.Carrier)
    (hmul : ∀ a b s, ∑ r, M s r * m1 a b r = ∑ a', ∑ b', m2 a' b' s * (M a' a * M b' b))
    (β : (Fin c1 → Fin 2) → k.Carrier) (t : Fin c2 → Fin 2) :
    ∑ t' : Fin c2 → Fin 2, (∏ y, M (t y) (t' y)) * ∑ a, ∑ b, m1 a b (t' e.j) * β (mergeLift e t' a b) =
    ∑ a, ∑ b, m2 a b (t e.j) * ∑ s : Fin c1 → Fin 2, (∏ x, M (mergeLift e t a b x) (s x)) * β s := by
  simp_rw [prod_lift]
  have rhs : ∑ a, ∑ b, m2 a b (t e.j) * ∑ s : Fin c1 → Fin 2, M a (s e.i1) * M b (s e.i2) *
      (∏ y ∈ Finset.univ.erase e.j, M (t y) (s (e.other y))) * β s =
      ∑ s : Fin c1 → Fin 2, β s * (∑ a, ∑ b, m2 a b (t e.j) * (M a (s e.i1) * M b (s e.i2))) *
        ∏ y ∈ Finset.univ.erase e.j, M (t y) (s (e.other y)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro s _
    ring
  rw [rhs]
  have step1 : ∀ t' : Fin c2 → Fin 2, (∏ y, M (t y) (t' y)) * ∑ a, ∑ b, m1 a b (t' e.j) * β (mergeLift e t' a b) =
      ∑ s : Fin c1 → Fin 2, (if (∀ y, y ≠ e.j → t' y = s (e.other y)) then
        (∏ y, M (t y) (t' y)) * m1 (s e.i1) (s e.i2) (t' e.j) * β s else 0) := by
    intro t'
    have h2 : ∀ s : Fin c1 → Fin 2, (if (∀ y, y ≠ e.j → t' y = s (e.other y)) then
        (∏ y, M (t y) (t' y)) * m1 (s e.i1) (s e.i2) (t' e.j) * β s else 0) =
        ∑ a, ∑ b, (if s = mergeLift e t' a b then (∏ y, M (t y) (t' y)) * m1 a b (t' e.j) * β s else 0) :=
      fun s => (lift_collapse e s t' (fun a b => (∏ y, M (t y) (t' y)) * m1 a b (t' e.j) * β s)).symm
    rw [Finset.sum_congr rfl (fun s _ => h2 s)]
    symm
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  simp_rw [step1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [sum_update (fun y => s (e.other y)) e.j
    (fun t' => (∏ y, M (t y) (t' y)) * m1 (s e.i1) (s e.i2) (t' e.j) * β s)]
  simp only [prod_upd, if_true]
  rw [← hmul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma split_collapse (e : MergeData c2 c1) (s : Fin c1 → Fin 2) (t' : Fin c2 → Fin 2)
    (G : Fin 2 → k.Carrier) :
    ∑ a : Fin 2, (if s = splitLift e t' a then G a else 0) =
      if (∀ y, y ≠ e.j → s y = t' (e.other y)) then G (s e.j) else 0 := by
  have iff : ∀ a, s = splitLift e t' a ↔ (a = s e.j ∧ ∀ y, y ≠ e.j → s y = t' (e.other y)) := by
    intro a
    constructor
    · rintro rfl
      exact ⟨by simp [splitLift], fun y hy => by simp [splitLift, hy]⟩
    · rintro ⟨ha, h⟩
      funext y
      unfold splitLift
      by_cases hy : y = e.j
      · rw [if_pos hy, hy, ha]
      · rw [if_neg hy, h y hy]
  simp_rw [iff]
  by_cases h : ∀ y, y ≠ e.j → s y = t' (e.other y)
  · rw [if_pos h, Finset.sum_eq_single (s e.j)]
    · rw [if_pos ⟨rfl, h⟩]
    · intro b _ hb; rw [if_neg]; rintro ⟨h2, _⟩; exact hb h2
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro a _
    rw [if_neg]; rintro ⟨_, h3⟩; exact h h3

lemma prod_upd2 {c : ℕ} (M : Fin 2 → Fin 2 → k.Carrier) (s u : Fin c → Fin 2) (j : Fin c) (a : Fin 2) :
    ∏ y, M (if y = j then a else u y) (s y) = M a (s j) * ∏ y ∈ Finset.univ.erase j, M (u y) (s y) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro y hy
  rw [if_neg (Finset.ne_of_mem_erase hy)]

lemma split_core (e : MergeData c2 c1) (M : Fin 2 → Fin 2 → k.Carrier) (d1 d2 : Fin 2 → Fin 2 → Fin 2 → k.Carrier)
    (hcomul : ∀ r a b, ∑ a', ∑ b', (M a a' * M b b') * d1 r a' b' = ∑ r', d2 r' a b * M r' r)
    (β : (Fin c1 → Fin 2) → k.Carrier) (t : Fin c2 → Fin 2) :
    ∑ t' : Fin c2 → Fin 2, (∏ x, M (t x) (t' x)) * ∑ a, d1 a (t' e.i1) (t' e.i2) * β (splitLift e t' a) =
    ∑ a, d2 a (t e.i1) (t e.i2) * ∑ s : Fin c1 → Fin 2, (∏ y, M (splitLift e t a y) (s y)) * β s := by
  simp only [splitLift, prod_upd2]
  have rhs : ∑ a, d2 a (t e.i1) (t e.i2) * ∑ s : Fin c1 → Fin 2, M a (s e.j) *
      (∏ y ∈ Finset.univ.erase e.j, M (t (e.other y)) (s y)) * β s =
      ∑ s : Fin c1 → Fin 2, β s * (∑ a, d2 a (t e.i1) (t e.i2) * M a (s e.j)) *
        ∏ y ∈ Finset.univ.erase e.j, M (t (e.other y)) (s y) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro a _
    ring
  rw [rhs]
  have step1 : ∀ t' : Fin c2 → Fin 2, (∏ x, M (t x) (t' x)) *
      ∑ a, d1 a (t' e.i1) (t' e.i2) * β (splitLift e t' a) =
      ∑ s : Fin c1 → Fin 2, (if (∀ y, y ≠ e.j → s y = t' (e.other y)) then
        (∏ x, M (t x) (t' x)) * d1 (s e.j) (t' e.i1) (t' e.i2) * β s else 0) := by
    intro t'
    have h2 : ∀ s : Fin c1 → Fin 2, (if (∀ y, y ≠ e.j → s y = t' (e.other y)) then
        (∏ x, M (t x) (t' x)) * d1 (s e.j) (t' e.i1) (t' e.i2) * β s else 0) =
        ∑ a, (if s = splitLift e t' a then (∏ x, M (t x) (t' x)) * d1 a (t' e.i1) (t' e.i2) * β s else 0) :=
      fun s => (split_collapse e s t' (fun a => (∏ x, M (t x) (t' x)) * d1 a (t' e.i1) (t' e.i2) * β s)).symm
    rw [Finset.sum_congr rfl (fun s _ => h2 s)]
    symm
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  simp_rw [step1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [sum_mergeLift e s (fun t' => (∏ x, M (t x) (t' x)) * d1 (s e.j) (t' e.i1) (t' e.i2) * β s)]
  simp only [prod_lift', lift_i1, lift_i2]
  rw [← hcomul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  ring

lemma edge_nat (F1 F2 : FrobAlg2 k) (φ : FrobIso k F1 F2) {a1 a2 : ℕ} (E : EdgeCobordism a1 a2)
    (β : StateSpace k a1) :
    tensorPower k a2 φ.mat (edgeMap k F1 E β) = edgeMap k F2 E (tensorPower k a1 φ.mat β) := by
  funext t
  cases E with
  | merge e =>
    have hmul : ∀ a b s, ∑ r, φ.mat s r * F1.mulC a b r =
        ∑ a', ∑ b', F2.mulC a' b' s * (φ.mat a' a * φ.mat b' b) := by
      intro a b s; have := φ.map_mul a b s; simpa only [finSum_eq, kmul] using this
    rw [tp_formula]
    simp only [edgeMap, mergeMap, finSum_eq, kmul, tp_formula]
    exact merge_core e φ.mat F1.mulC F2.mulC hmul β t
  | split e =>
    have hcomul : ∀ r a b, ∑ a', ∑ b', (φ.mat a a' * φ.mat b b') * F1.comulC r a' b' =
        ∑ r', F2.comulC r' a b * φ.mat r' r := by
      intro r a b; have := φ.map_comul r a b; simpa only [finSum_eq, kmul] using this
    rw [tp_formula]
    simp only [edgeMap, splitMap, finSum_eq, kmul, tp_formula]
    exact split_core e φ.mat F1.comulC F2.comulC hcomul β t

lemma tp_sum {c n : ℕ} (M : Fin 2 → Fin 2 → k.Carrier) (G : Fin n → (Fin c → Fin 2) → k.Carrier)
    (t : Fin c → Fin 2) :
    tensorPower k c M (fun s => fieldFinSum k (fun i => G i s)) t =
      fieldFinSum k (fun i => tensorPower k c M (G i) t) := by
  rw [tp_formula', finSum_eq]
  simp_rw [tp_formula', finSum_eq, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma tp_dite {c : ℕ} (M : Fin 2 → Fin 2 → k.Carrier) (P : Prop) [Decidable P] (K : k.Carrier)
    (E : P → (Fin c → Fin 2) → k.Carrier) (t : Fin c → Fin 2) :
    tensorPower k c M (fun s => if h : P then k.mul K (E h s) else k.zero) t =
      if h : P then k.mul K (tensorPower k c M (E h) t) else k.zero := by
  by_cases h : P
  · simp only [dif_pos h, tp_formula', kmul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _; ring
  · simp only [dif_neg h, tp_formula', kzero, mul_zero, Finset.sum_const_zero]

lemma tp_const_mul {c : ℕ} (M : Fin 2 → Fin 2 → k.Carrier) (K : k.Carrier)
    (G : (Fin c → Fin 2) → k.Carrier) (t : Fin c → Fin 2) :
    tensorPower k c M (fun s => k.mul K (G s)) t = k.mul K (tensorPower k c M G t) := by
  simp only [tp_formula', kmul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _; ring

lemma cube_nat (F1 F2 : FrobAlg2 k) (φ : FrobIso k F1 F2) (D : LinkCube) (r : ℕ) (α : CubeCochain k D r) :
    cubeTensorMap k D φ.mat (r + 1) (cubeDiff k F1 D r α) =
      cubeDiff k F2 D r (cubeTensorMap k D φ.mat r α) := by
  funext w hw t
  unfold cubeTensorMap cubeDiff
  rw [tp_sum]
  congr 1
  funext i
  by_cases hi : w i = true
  · simp only [dif_pos hi]
    refine (tp_const_mul _ _ _ _).trans ?_
    congr 1
    exact congrFun (edge_nat F1 F2 φ _ _) t
  · simp only [dif_neg hi]
    rw [tp_formula']
    simp only [kzero, mul_zero, Finset.sum_const_zero]

end Nat

section P2
variable (k : FieldCharNe3)

lemma part2a (p : Poly2 k) :
    (fun idx : Fin 2 => (poly2Diag k p).val idx.val) =
      frobMulVec k (krFrobAlg k) (fun idx : Fin 2 × Fin 2 => p.val idx.1.val idx.2.val) := by
  funext idx
  fin_cases idx <;>
    simp [poly2Diag, frobMulVec, krFrobAlg, finSum_eq, kmul, kadd, kzero, kone, Fin.sum_univ_two]

lemma part2b (p : Poly1 k) :
    (fun idx : Fin 2 × Fin 2 => (poly1KRSplit k p).val idx.1.val idx.2.val) =
      frobComulVec k (krFrobAlg k) (fun idx : Fin 2 => p.val idx.val) := by
  funext idx
  rcases idx with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [poly1KRSplit, frobComulVec, krFrobAlg, finSum_eq, kmul, kadd, kzero, kone, Fin.sum_univ_two]

lemma kr_frob : IsCommFrobAlg2 k (krFrobAlg k) := by
  have h3 := three_ne k
  unfold IsCommFrobAlg2
  simp only [finSum_eq, kmul, kzero, kone, kthree, kinv3', krFrobAlg, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c r; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases r <;> simp
  · intro a b r; fin_cases a <;> fin_cases b <;> fin_cases r <;> simp
  · intro a r; fin_cases a <;> fin_cases r <;> simp
  · intro a b c r; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases r <;> simp
  · intro a b r; fin_cases a <;> fin_cases b <;> fin_cases r <;> simp
  · intro a r; fin_cases a <;> fin_cases r <;> simp [h3]
  · intro a b c d; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

lemma kh_frob : IsCommFrobAlg2 k (khFrobAlg k) := by
  unfold IsCommFrobAlg2
  simp only [finSum_eq, kmul, kzero, kone, khFrobAlg, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c r; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases r <;> simp
  · intro a b r; fin_cases a <;> fin_cases b <;> fin_cases r <;> simp
  · intro a r; fin_cases a <;> fin_cases r <;> simp
  · intro a b c r; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases r <;> simp
  · intro a b r; fin_cases a <;> fin_cases b <;> fin_cases r <;> simp
  · intro a r; fin_cases a <;> fin_cases r <;> simp
  · intro a b c d; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

noncomputable def krkhIso : FrobIso k (krFrobAlg k) (khFrobAlg k) where
  mat r a := if r = a then (if a.val = 0 then 1 else (3 : k.Carrier)⁻¹) else 0
  invMat r a := if r = a then (if a.val = 0 then 1 else (3 : k.Carrier)) else 0
  left_inv := by
    have h3 := three_ne k
    simp only [finSum_eq, kmul, kzero, kone, Fin.sum_univ_two]
    intro a c; fin_cases a <;> fin_cases c <;> simp [h3]
  right_inv := by
    have h3 := three_ne k
    simp only [finSum_eq, kmul, kzero, kone, Fin.sum_univ_two]
    intro a c; fin_cases a <;> fin_cases c <;> simp [h3]
  map_mul := by
    simp only [finSum_eq, kmul, kzero, kone, krFrobAlg, khFrobAlg, Fin.sum_univ_two]
    intro a b s; fin_cases a <;> fin_cases b <;> fin_cases s <;> simp
  map_comul := by
    have h3 := three_ne k
    simp only [finSum_eq, kmul, kzero, kone, kthree, krFrobAlg, khFrobAlg, Fin.sum_univ_two]
    intro r a b; fin_cases r <;> fin_cases a <;> fin_cases b <;> simp <;> field_simp
  map_unit := by
    simp only [finSum_eq, kmul, kzero, kone, krFrobAlg, khFrobAlg, Fin.sum_univ_two]
    intro s; fin_cases s <;> simp
  map_counit := by
    simp only [finSum_eq, kmul, kzero, kone, kinv3, krFrobAlg, khFrobAlg, Fin.sum_univ_two]
    intro r; fin_cases r <;> simp

end P2

end OMA.X92307

namespace OMA.X92307
open OMA.S_mo_92307

section P1
variable (k : FieldCharNe3)

lemma poly1_ext (p q : Poly1 k) (h : ∀ n, p.val n = q.val n) : p = q := Subtype.ext (funext h)
lemma poly2_ext (p q : Poly2 k) (h : ∀ i j, p.val i j = q.val i j) : p = q :=
  Subtype.ext (funext fun i => funext (h i))

def trunc1 (v : Fin 2 → k.Carrier) : Poly1 k :=
  ⟨fun n => if h : n < 2 then v ⟨n, h⟩ else k.zero, ⟨1, fun n hn => by
    simp only [show ¬ n < 2 by omega, dite_false]⟩⟩

def trunc2 (v : Fin 2 × Fin 2 → k.Carrier) : Poly2 k :=
  ⟨fun i j => if h : i < 2 ∧ j < 2 then v (⟨i, h.1⟩, ⟨j, h.2⟩) else k.zero, ⟨1, 1, fun i j hij => by
    dsimp only; rw [dif_neg (by omega)]⟩⟩

lemma p1x0 (p : Poly1 k) : (poly1MulThreeXSq k p).val 0 = 0 := rfl
lemma p1x1 (p : Poly1 k) : (poly1MulThreeXSq k p).val 1 = 0 := rfl
lemma p1x2 (p : Poly1 k) (m : ℕ) : (poly1MulThreeXSq k p).val (m + 2) = 3 * p.val m := by
  show k.mul (fieldThree k) (p.val m) = _; rw [kmul, kthree]
lemma p2x0 (p : Poly2 k) (j : ℕ) : (poly2MulThreeXSq k p).val 0 j = 0 := rfl
lemma p2x1 (p : Poly2 k) (j : ℕ) : (poly2MulThreeXSq k p).val 1 j = 0 := rfl
lemma p2x2 (p : Poly2 k) (i j : ℕ) : (poly2MulThreeXSq k p).val (i + 2) j = 3 * p.val i j := by
  show k.mul (fieldThree k) (p.val i j) = _; rw [kmul, kthree]
lemma p2x_gen (p : Poly2 k) (i j : ℕ) :
    (poly2MulThreeXSq k p).val i j = if 2 ≤ i then 3 * p.val (i - 2) j else 0 := by
  rcases i with _ | _ | i
  · rfl
  · rfl
  · rw [if_pos (by omega)]; exact p2x2 k p i j
lemma p2y0 (p : Poly2 k) (i : ℕ) : (poly2MulThreeYSq k p).val i 0 = 0 := rfl
lemma p2y1 (p : Poly2 k) (i : ℕ) : (poly2MulThreeYSq k p).val i 1 = 0 := rfl
lemma p2y2 (p : Poly2 k) (i j : ℕ) : (poly2MulThreeYSq k p).val i (j + 2) = 3 * p.val i j := by
  show k.mul (fieldThree k) (p.val i j) = _; rw [kmul, kthree]
lemma p2y_gen (p : Poly2 k) (i j : ℕ) :
    (poly2MulThreeYSq k p).val i j = if 2 ≤ j then 3 * p.val i (j - 2) else 0 := by
  rcases j with _ | _ | j
  · rfl
  · rfl
  · rw [if_pos (by omega)]; exact p2y2 k p i j
lemma p1add (p q : Poly1 k) (n : ℕ) : (poly1Add k p q).val n = p.val n + q.val n := rfl
lemma p1neg (p : Poly1 k) (n : ℕ) : (poly1Neg k p).val n = - p.val n := rfl
lemma p2add (p q : Poly2 k) (i j : ℕ) : (poly2Add k p q).val i j = p.val i j + q.val i j := rfl
lemma p2neg (p : Poly2 k) (i j : ℕ) : (poly2Neg k p).val i j = - p.val i j := rfl
lemma p1zero (n : ℕ) : (poly1Zero k).val n = 0 := rfl
lemma p2zero (i j : ℕ) : (poly2Zero k).val i j = 0 := rfl

lemma unk_rel (p : Poly1 k) : ∃ y : Poly1 k,
    poly1Add k (trunc1 k (fun idx => p.val idx.val)) (poly1Neg k p) = poly1MulThreeXSq k y := by
  have h3 := three_ne k
  obtain ⟨N, hN⟩ := p.property
  refine ⟨⟨fun m => -(p.val (m + 2)) * 3⁻¹, ⟨N, fun m hm => ?_⟩⟩, ?_⟩
  · show -(p.val (m + 2)) * 3⁻¹ = 0
    rw [show p.val (m + 2) = 0 from hN (m + 2) (by omega)]; simp
  · apply poly1_ext
    intro n
    rcases n with _ | _ | m
    all_goals try rw [show m + 1 + 1 = m + 2 from rfl]
    · rw [p1add, p1neg, p1x0]; simp [trunc1]
    · rw [p1add, p1neg, p1x1]; simp [trunc1]
    · rw [p1add, p1neg, p1x2]
      show (if h : m + 2 < 2 then p.val (m + 2) else 0) + _ = _
      rw [dif_neg (by omega)]; field_simp; ring

lemma part1a : ∃ inv1 : (Fin 2 → k.Carrier) → MFH0 (krUnknotMF k),
    (∀ x, inv1 (krUnknotH0ToVec k x) = x) ∧ (∀ v, krUnknotH0ToVec k (inv1 v) = v) := by
  refine ⟨fun v => Quot.mk _ ⟨trunc1 k v, rfl⟩, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | mk a =>
      apply Quot.sound
      exact unk_rel k a.val
  · intro v; funext idx; fin_cases idx <;> rfl

lemma unk_ker (p : Poly1 k) (h : poly1MulThreeXSq k p = poly1Zero k) : p = poly1Zero k := by
  have h3 := three_ne k
  apply poly1_ext
  intro n
  have := congrArg (fun p : Poly1 k => p.val (n + 2)) h
  change (poly1MulThreeXSq k p).val (n + 2) = 0 at this
  rw [p1x2] at this
  rw [p1zero]
  exact (mul_eq_zero.mp this).resolve_left h3

lemma part1b : ∀ x y : MFH1 (krUnknotMF k), x = y := by
  intro x y
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b =>
      have : a = b := Subtype.ext ((unk_ker k a.val a.property).trans (unk_ker k b.val b.property).symm)
      rw [this]

lemma tc_rel (p q : Poly2 k) (hq : poly2MulThreeYSq k q = poly2Zero k) : ∃ u v : Poly2 k,
    ((poly2Add k (trunc2 k (fun idx => p.val idx.1.val idx.2.val)) (poly2Neg k p), poly2Add k (poly2Zero k) (poly2Neg k q))
      : Poly2 k × Poly2 k) = (poly2Add k (poly2MulThreeXSq k u) (poly2MulThreeYSq k v), poly2Zero k) := by
  have h3 := three_ne k
  have ha2 : ∀ i j, q.val i j = 0 := by
    intro i j
    have := congrArg (fun r : Poly2 k => r.val i (j + 2)) hq
    change (poly2MulThreeYSq k q).val i (j + 2) = 0 at this
    rw [p2y2] at this
    exact (mul_eq_zero.mp this).resolve_left h3
  obtain ⟨Nx, Ny, hN⟩ := p.property
  refine ⟨⟨fun i j => -(p.val (i + 2) j) * 3⁻¹, ⟨Nx, Ny, fun i j hij => ?_⟩⟩,
    ⟨fun i j => if i < 2 then -(p.val i (j + 2)) * 3⁻¹ else 0, ⟨Nx, Ny, fun i j hij => ?_⟩⟩, ?_⟩
  · show -(p.val (i + 2) j) * 3⁻¹ = 0
    rw [show p.val (i + 2) j = 0 from hN _ _ (by omega)]; simp
  · show (if i < 2 then -(p.val i (j + 2)) * 3⁻¹ else 0) = 0
    split_ifs
    · rw [show p.val i (j + 2) = 0 from hN _ _ (by omega)]; simp
    · rfl
  · apply Prod.ext
    · apply poly2_ext; intro i j
      simp only [p2add, p2neg, p2x_gen, p2y_gen]
      show (if h : i < 2 ∧ j < 2 then p.val i j else 0) + -p.val i j =
        (if 2 ≤ i then 3 * (-(p.val (i - 2 + 2) j) * 3⁻¹) else 0) +
        (if 2 ≤ j then 3 * (if i < 2 then -(p.val i (j - 2 + 2)) * 3⁻¹ else 0) else 0)
      by_cases hi : 2 ≤ i
      · rw [dif_neg (by omega), if_pos hi, Nat.sub_add_cancel hi]
        by_cases hj : 2 ≤ j
        · rw [if_pos hj, if_neg (by omega)]; field_simp; ring
        · rw [if_neg hj]; field_simp; ring
      · rw [if_neg hi]
        by_cases hj : 2 ≤ j
        · rw [dif_neg (by omega), if_pos hj, if_pos (by omega), Nat.sub_add_cancel hj]; field_simp
        · rw [dif_pos (by omega), if_neg hj]; ring
    · apply poly2_ext; intro i j
      rw [p2add, p2neg, p2zero, ha2]; simp

lemma part1c : ∃ inv2 : (Fin 2 × Fin 2 → k.Carrier) → MFH0 (krTwoCircleMF k),
    (∀ x, inv2 (krTwoCircleH0ToVec k x) = x) ∧ (∀ v, krTwoCircleH0ToVec k (inv2 v) = v) := by
  have hz : ((poly2MulThreeYSq k (poly2Zero k), poly2Neg k (poly2MulThreeXSq k (poly2Zero k)))
      : Poly2 k × Poly2 k) = (poly2Zero k, poly2Zero k) := by
    apply Prod.ext
    · apply poly2_ext; intro i j
      rcases j with _ | _ | j
      · rfl
      · rfl
      · rw [show j + 1 + 1 = j + 2 from rfl, p2y2, p2zero, p2zero, mul_zero]
    · apply poly2_ext; intro i j
      rw [p2neg]
      rcases i with _ | _ | i
      · rw [p2x0]; simp; rfl
      · rw [p2x1]; simp; rfl
      · rw [show i + 1 + 1 = i + 2 from rfl, p2x2, p2zero, p2zero]; simp
  refine ⟨fun v => Quot.mk _ ⟨(trunc2 k v, poly2Zero k), hz⟩, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | mk a =>
      apply Quot.sound
      obtain ⟨u, v, h⟩ := tc_rel k a.val.1 a.val.2 (congrArg Prod.fst a.property)
      exact ⟨(u, v), h⟩
  · intro v; funext idx; rcases idx with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

lemma tc_ker (p q : Poly2 k) (h : poly2Add k (poly2MulThreeXSq k p) (poly2MulThreeYSq k q) = poly2Zero k) :
    (∀ i j, j < 2 → p.val i j = 0) ∧ (∀ i j, i < 2 → q.val i j = 0) ∧
      (∀ i j, q.val (i + 2) j = - p.val i (j + 2)) := by
  have h3 := three_ne k
  have h := fun i j => congrArg (fun r : Poly2 k => r.val i j) h
  change ∀ i j, (poly2Add k (poly2MulThreeXSq k p) (poly2MulThreeYSq k q)).val i j = 0 at h
  simp only [p2add] at h
  refine ⟨fun i j hj => ?_, fun i j hi => ?_, fun i j => ?_⟩
  · have := h (i + 2) j
    rw [p2x2] at this
    rcases j with _ | _ | j
    · rw [p2y0, add_zero] at this; exact (mul_eq_zero.mp this).resolve_left h3
    · rw [p2y1, add_zero] at this; exact (mul_eq_zero.mp this).resolve_left h3
    · omega
  · have := h i (j + 2)
    rw [p2y2] at this
    rcases i with _ | _ | i
    · rw [p2x0, zero_add] at this; exact (mul_eq_zero.mp this).resolve_left h3
    · rw [p2x1, zero_add] at this; exact (mul_eq_zero.mp this).resolve_left h3
    · omega
  · have := h (i + 2) (j + 2)
    rw [p2x2, p2y2] at this
    have : 3 * (p.val i (j + 2) + q.val (i + 2) j) = 0 := by rw [mul_add]; exact this
    have := (mul_eq_zero.mp this).resolve_left h3
    linear_combination this

lemma tc_h1 (a1 a2 b1 b2 : Poly2 k)
    (ha : poly2Add k (poly2MulThreeXSq k a1) (poly2MulThreeYSq k a2) = poly2Zero k)
    (hb : poly2Add k (poly2MulThreeXSq k b1) (poly2MulThreeYSq k b2) = poly2Zero k) :
    ∃ c : Poly2 k × Poly2 k, ((poly2Add k a1 (poly2Neg k b1), poly2Add k a2 (poly2Neg k b2)) : Poly2 k × Poly2 k)
      = (poly2MulThreeYSq k c.2, poly2Neg k (poly2MulThreeXSq k c.2)) := by
  obtain ⟨ha1, ha2, ha3⟩ := tc_ker k a1 a2 ha
  obtain ⟨hb1, hb2, hb3⟩ := tc_ker k b1 b2 hb
  have h3 := three_ne k
  obtain ⟨Nx, Ny, hN⟩ := a1.property
  obtain ⟨Mx, My, hM⟩ := b1.property
  refine ⟨(poly2Zero k, ⟨fun i j => (a1.val i (j + 2) - b1.val i (j + 2)) * 3⁻¹,
    ⟨max Nx Mx, max Ny My, fun i j hij => ?_⟩⟩), ?_⟩
  · show (a1.val i (j + 2) - b1.val i (j + 2)) * 3⁻¹ = 0
    rw [show a1.val i (j + 2) = 0 from hN _ _ (by omega),
      show b1.val i (j + 2) = 0 from hM _ _ (by omega)]; simp
  · apply Prod.ext
    · apply poly2_ext; intro i j
      rw [p2add, p2neg]
      rcases j with _ | _ | j
      · rw [p2y0, ha1 _ _ (by omega), hb1 _ _ (by omega)]; simp
      · rw [p2y1, ha1 _ _ (by omega), hb1 _ _ (by omega)]; simp
      · rw [show j + 1 + 1 = j + 2 from rfl, p2y2]
        show _ = 3 * ((a1.val i (j + 2) - b1.val i (j + 2)) * 3⁻¹)
        field_simp; ring
    · apply poly2_ext; intro i j
      rw [p2add, p2neg, p2neg]
      rcases i with _ | _ | i
      · rw [p2x0, ha2 _ _ (by omega), hb2 _ _ (by omega)]; simp
      · rw [p2x1, ha2 _ _ (by omega), hb2 _ _ (by omega)]; simp
      · rw [show i + 1 + 1 = i + 2 from rfl, p2x2, ha3, hb3]
        show _ = -(3 * ((a1.val i (j + 2) - b1.val i (j + 2)) * 3⁻¹))
        field_simp; ring

lemma part1d : ∀ x y : MFH1 (krTwoCircleMF k), x = y := by
  intro x y
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b =>
      apply Quot.sound
      exact tc_h1 k a.val.1 a.val.2 b.val.1 b.val.2 (congrArg Prod.fst a.property) (congrArg Prod.fst b.property)

end P1

end OMA.X92307

namespace OMA.X92307
open OMA.S_mo_92307

section P4
variable (k : FieldCharNe3) (F : FrobAlg2 k)

lemma d0_tf (α : CubeCochain k hopfCube 0) (hw : hammingWeightAux (![true, false] : Fin 2 → Bool) = 1)
    (s : Fin 1 → Fin 2) :
    cubeDiff k F hopfCube 0 α ![true, false] hw s =
      k.add (k.add k.zero (k.mul k.one (mergeMap k F merge2to1 (α (toggleBit (N := 2) ![true, false] 0) rfl) s))) k.zero := rfl

lemma d0_ft (α : CubeCochain k hopfCube 0) (hw : hammingWeightAux (![false, true] : Fin 2 → Bool) = 1)
    (s : Fin 1 → Fin 2) :
    cubeDiff k F hopfCube 0 α ![false, true] hw s =
      k.add (k.add k.zero k.zero) (k.mul k.one (mergeMap k F merge2to1 (α (toggleBit (N := 2) ![false, true] 1) rfl) s)) := rfl

lemma d1_tt (β : CubeCochain k hopfCube 1) (hw : hammingWeightAux (![true, true] : Fin 2 → Bool) = 2)
    (s : Fin 2 → Fin 2) :
    cubeDiff k F hopfCube 1 β ![true, true] hw s =
      k.add (k.add k.zero (k.mul k.one (splitMap k F merge2to1 (β (toggleBit (N := 2) ![true, true] 0) rfl) s)))
        (k.mul (k.neg k.one) (splitMap k F merge2to1 (β (toggleBit (N := 2) ![true, true] 1) rfl) s)) := rfl

lemma mm_eval (A : StateSpace k 2) (s : Fin 1 → Fin 2) :
    mergeMap k F merge2to1 A s = ∑ a, ∑ b, F.mulC a b (s 0) * A ![a, b] := by
  simp only [mergeMap, finSum_eq, kmul]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  congr 2
  funext x; fin_cases x <;> rfl

lemma sm_eval (B : StateSpace k 1) (s : Fin 2 → Fin 2) :
    splitMap k F merge2to1 B s = ∑ a, F.comulC a (s 0) (s 1) * B (fun _ => a) := by
  simp only [splitMap, finSum_eq, kmul]
  apply Finset.sum_congr rfl; intro a _
  congr 2
  funext x; fin_cases x; rfl

lemma cochain_congr {r : ℕ} (α : CubeCochain k hopfCube r) (v v' : Fin 2 → Bool) (hv : v = v')
    (h : hammingWeightAux v = r) (h' : hammingWeightAux v' = r) : HEq (α v h) (α v' h') := by
  subst hv; rfl

lemma vec2 (v : Fin 2 → Bool) : ∃ b0 b1, v = ![b0, b1] :=
  ⟨v 0, v 1, by funext i; fin_cases i <;> rfl⟩

lemma state2 (s : Fin 2 → Fin 2) : s = ![s 0, s 1] := by funext i; fin_cases i <;> rfl
lemma state1 (s : Fin 1 → Fin 2) : s = fun _ => s 0 := by funext i; fin_cases i; rfl

end P4

end OMA.X92307

namespace OMA.X92307
open OMA.S_mo_92307

section P4b
variable (k : FieldCharNe3) (F : FrobAlg2 k)

lemma hw_cases (w : Fin 2 → Bool) : (w = ![false, false] ∧ hammingWeightAux w = 0) ∨
    (w = ![true, false] ∧ hammingWeightAux w = 1) ∨ (w = ![false, true] ∧ hammingWeightAux w = 1) ∨
    (w = ![true, true] ∧ hammingWeightAux w = 2) := by
  obtain ⟨b0, b1, rfl⟩ := vec2 w
  cases b0 <;> cases b1 <;> simp <;> rfl

lemma circ_pos (w : Fin 2 → Bool) : 0 < hopfCube.circles w := by
  show 0 < (if w 0 = w 1 then 2 else 1); split_ifs <;> omega

lemma circ_two (w : Fin 2 → Bool) (h : w 0 = w 1) : 1 < hopfCube.circles w := by
  show 1 < (if w 0 = w 1 then 2 else 1); rw [if_pos h]; omega

lemma w0_eq (w : Fin 2 → Bool) (h : hammingWeightAux w = 0) : w = ![false, false] := by
  rcases hw_cases w with ⟨e, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> first | exact e | omega

lemma w2_eq (w : Fin 2 → Bool) (h : hammingWeightAux w = 2) : w = ![true, true] := by
  rcases hw_cases w with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨e, _⟩ <;> first | exact e | omega

lemma w0_c (w : Fin 2 → Bool) (h : hammingWeightAux w = 0) : w 0 = w 1 := by rw [w0_eq w h]; rfl
lemma w2_c (w : Fin 2 → Bool) (h : hammingWeightAux w = 2) : w 0 = w 1 := by rw [w2_eq w h]; rfl

lemma tog_tf (α : CubeCochain k hopfCube 0) :
    α (toggleBit (N := 2) ![true, false] 0) rfl = α ![false, false] rfl :=
  eq_of_heq (cochain_congr k α _ _ (by funext j; fin_cases j <;> rfl) rfl rfl)
lemma tog_ft (α : CubeCochain k hopfCube 0) :
    α (toggleBit (N := 2) ![false, true] 1) rfl = α ![false, false] rfl :=
  eq_of_heq (cochain_congr k α _ _ (by funext j; fin_cases j <;> rfl) rfl rfl)
lemma tog_tt0 (β : CubeCochain k hopfCube 1) :
    β (toggleBit (N := 2) ![true, true] 0) rfl = β ![false, true] rfl :=
  eq_of_heq (cochain_congr k β _ _ (by funext j; fin_cases j <;> rfl) rfl rfl)
lemma tog_tt1 (β : CubeCochain k hopfCube 1) :
    β (toggleBit (N := 2) ![true, true] 1) rfl = β ![true, false] rfl :=
  eq_of_heq (cochain_congr k β _ _ (by funext j; fin_cases j <;> rfl) rfl rfl)

variable (hm : ∀ a b r : Fin 2, F.mulC a b r = if a.val + b.val = r.val then 1 else 0)
include hm

lemma mm_val (A : StateSpace k 2) (s : Fin 1 → Fin 2) :
    k.add (k.add k.zero (k.mul k.one (mergeMap k F merge2to1 A s))) k.zero =
      if s 0 = 0 then A ![0, 0] else A ![0, 1] + A ![1, 0] := by
  rw [mm_eval]
  simp only [kadd, kmul, kzero, kone, Fin.sum_univ_two, hm]
  generalize s 0 = r
  fin_cases r <;> simp

lemma mm_val' (A : StateSpace k 2) (s : Fin 1 → Fin 2) :
    k.add (k.add k.zero k.zero) (k.mul k.one (mergeMap k F merge2to1 A s)) =
      if s 0 = 0 then A ![0, 0] else A ![0, 1] + A ![1, 0] := by
  rw [mm_eval]
  simp only [kadd, kmul, kzero, kone, Fin.sum_univ_two, hm]
  generalize s 0 = r
  fin_cases r <;> simp

lemma d0_val_tf (α : CubeCochain k hopfCube 0) (hw : hammingWeightAux (![true, false] : Fin 2 → Bool) = 1)
    (s : Fin 1 → Fin 2) :
    cubeDiff k F hopfCube 0 α ![true, false] hw s =
      if s 0 = 0 then α ![false, false] rfl ![0, 0]
      else α ![false, false] rfl ![0, 1] + α ![false, false] rfl ![1, 0] :=
  (d0_tf k F α hw s).trans ((congrArg (fun A => k.add (k.add k.zero (k.mul k.one (mergeMap k F merge2to1 A s))) k.zero)
    (tog_tf k α)).trans (mm_val k F hm (α ![false, false] rfl) s))

lemma d0_val_ft (α : CubeCochain k hopfCube 0) (hw : hammingWeightAux (![false, true] : Fin 2 → Bool) = 1)
    (s : Fin 1 → Fin 2) :
    cubeDiff k F hopfCube 0 α ![false, true] hw s =
      if s 0 = 0 then α ![false, false] rfl ![0, 0]
      else α ![false, false] rfl ![0, 1] + α ![false, false] rfl ![1, 0] :=
  (d0_ft k F α hw s).trans ((congrArg (fun A => k.add (k.add k.zero k.zero) (k.mul k.one (mergeMap k F merge2to1 A s)))
    (tog_ft k α)).trans (mm_val' k F hm (α ![false, false] rfl) s))

noncomputable def G0 (v : Fin 2 → k.Carrier) (a b : Fin 2) : k.Carrier :=
  if a = 0 then (if b = 0 then 0 else v 0) else (if b = 0 then -(v 0) else v 1)

def coch0 (G : Fin 2 → Fin 2 → k.Carrier) : CubeCochain k hopfCube 0 :=
  fun w h s => G (s ⟨0, circ_pos w⟩) (s ⟨1, circ_two w (w0_c w h)⟩)

omit hm in
lemma coch0_eval (G : Fin 2 → Fin 2 → k.Carrier) (a b : Fin 2) :
    (coch0 k G ![false, false] rfl : StateSpace k 2) ![a, b] = G a b := rfl

theorem hopfH0 : ∃ (f : CubeH0 k F hopfCube → (Fin 2 → k.Carrier))
    (g : (Fin 2 → k.Carrier) → CubeH0 k F hopfCube), (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v) := by
  have hz : ∀ v, cubeDiff k F hopfCube 0 (coch0 k (G0 k v)) = cubeCochainZero k hopfCube 1 := by
    intro v
    funext w hw s
    rcases hw_cases w with ⟨rfl, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h2⟩
    · exact absurd (h2.symm.trans hw) (by decide)
    · refine (d0_val_tf k F hm _ hw s).trans ?_
      simp only [coch0_eval, G0]; split_ifs <;> simp <;> rfl
    · refine (d0_val_ft k F hm _ hw s).trans ?_
      simp only [coch0_eval, G0]; split_ifs <;> simp <;> rfl
    · exact absurd (h2.symm.trans hw) (by decide)
  refine ⟨fun x => ![x.val ![false, false] rfl ![0, 1], x.val ![false, false] rfl ![1, 1]],
    fun v => ⟨coch0 k (G0 k v), hz v⟩, ?_, ?_⟩
  · intro x
    have K := fun (s : Fin 1 → Fin 2) => congrFun (congrFun (congrFun x.property ![true, false]) rfl) s
    have K1 : x.val ![false, false] rfl ![0, 0] = 0 :=
      ((d0_val_tf k F hm _ rfl (fun _ => 0)).symm.trans (K _)).symm.trans (if_pos rfl) |>.symm
    have K2 : x.val ![false, false] rfl ![0, 1] + x.val ![false, false] rfl ![1, 0] = 0 :=
      ((d0_val_tf k F hm _ rfl (fun _ => 1)).symm.trans (K _)).symm.trans (if_neg (by decide)) |>.symm
    apply Subtype.ext
    funext w h s
    obtain rfl := w0_eq w h
    revert s
    show ∀ s : Fin 2 → Fin 2, G0 k _ (s 0) (s 1) = x.val ![false, false] rfl s
    intro s
    obtain ⟨a, b, rfl⟩ : ∃ a b, s = ![a, b] := ⟨s 0, s 1, state2 s⟩
    show G0 k _ a b = _
    fin_cases a <;> fin_cases b <;> simp [G0]
    · exact K1.symm
    · exact (eq_neg_of_add_eq_zero_right K2).symm
  · intro v; funext i; fin_cases i <;> rfl

end P4b

end OMA.X92307

namespace OMA.X92307
open OMA.S_mo_92307

section P4c
variable (k : FieldCharNe3) (F : FrobAlg2 k)

noncomputable def spl (c : k.Carrier) (B : StateSpace k 1) (s0 s1 : Fin 2) : k.Carrier :=
  if s0 = 0 ∧ s1 = 0 then 0 else if s0 = 1 ∧ s1 = 1 then c * B (fun _ => 1) else c * B (fun _ => 0)

variable (c : k.Carrier) (hc : ∀ r a b : Fin 2, F.comulC r a b = if a.val + b.val = r.val + 1 then c else 0)
include hc

lemma sm_val (B1 B2 : StateSpace k 1) (s : Fin 2 → Fin 2) :
    k.add (k.add k.zero (k.mul k.one (splitMap k F merge2to1 B2 s))) (k.mul (k.neg k.one) (splitMap k F merge2to1 B1 s))
      = spl k c B2 (s 0) (s 1) - spl k c B1 (s 0) (s 1) := by
  rw [sm_eval, sm_eval]
  simp only [kadd, kmul, kzero, kone, kneg, Fin.sum_univ_two, hc]
  generalize s 0 = a
  generalize s 1 = b
  fin_cases a <;> fin_cases b <;> simp [spl] <;> ring

lemma d1_val (β : CubeCochain k hopfCube 1) (hw : hammingWeightAux (![true, true] : Fin 2 → Bool) = 2)
    (s : Fin 2 → Fin 2) :
    cubeDiff k F hopfCube 1 β ![true, true] hw s =
      spl k c (β ![false, true] rfl) (s 0) (s 1) - spl k c (β ![true, false] rfl) (s 0) (s 1) :=
  (d1_tt k F β hw s).trans ((congrArg (fun B => k.add (k.add k.zero (k.mul k.one (splitMap k F merge2to1 B s)))
    (k.mul (k.neg k.one) (splitMap k F merge2to1 (β (toggleBit (N := 2) ![true, true] 1) rfl) s))) (tog_tt0 k β)).trans
    ((congrArg (fun B => k.add (k.add k.zero (k.mul k.one (splitMap k F merge2to1 (β ![false, true] rfl) s)))
    (k.mul (k.neg k.one) (splitMap k F merge2to1 B s))) (tog_tt1 k β)).trans
    (sm_val k F c hc (β ![true, false] rfl) (β ![false, true] rfl) s)))

end P4c

end OMA.X92307

namespace OMA.X92307
open OMA.S_mo_92307

section P4d
variable (k : FieldCharNe3) (F : FrobAlg2 k)
  (hm : ∀ a b r : Fin 2, F.mulC a b r = if a.val + b.val = r.val then 1 else 0)
  (c : k.Carrier) (hc : ∀ r a b : Fin 2, F.comulC r a b = if a.val + b.val = r.val + 1 then c else 0)
  (hc0 : c ≠ 0)
include hm hc

omit hm hc in
lemma spl_eq (B1 B2 : StateSpace k 1) (h : ∀ a, B2 (fun _ => a) = B1 (fun _ => a)) (s0 s1 : Fin 2) :
    spl k c B2 s0 s1 - spl k c B1 s0 s1 = 0 := by
  simp only [spl, h]; simp

theorem hopf_d1d0 (α : CubeCochain k hopfCube 0) :
    cubeDiff k F hopfCube 1 (cubeDiff k F hopfCube 0 α) = cubeCochainZero k hopfCube 2 := by
  funext w hw
  obtain rfl := w2_eq w hw
  refine funext fun (s : Fin 2 → Fin 2) => ?_
  show _ = k.zero
  refine (d1_val k F c hc _ hw s).trans ?_
  have e : ∀ a : Fin 2, (cubeDiff k F hopfCube 0 α ![false, true] rfl (fun _ => a) : k.Carrier) =
      cubeDiff k F hopfCube 0 α ![true, false] rfl (fun _ => a) := by
    intro a
    exact (d0_val_ft k F hm α rfl (fun _ => a)).trans (d0_val_tf k F hm α rfl (fun _ => a)).symm
  exact spl_eq k c _ _ e (s 0) (s 1)

omit hm in
include hc0 in
lemma ker1 (β : CubeCochain k hopfCube 1) (hβ : cubeDiff k F hopfCube 1 β = cubeCochainZero k hopfCube 2) (a : Fin 2) :
    (β ![false, true] rfl (fun _ => a) : k.Carrier) = β ![true, false] rfl (fun _ => a) := by
  have K := fun s => (d1_val k F c hc β rfl s).symm.trans (congrFun (congrFun (congrFun hβ ![true, true]) rfl) s)
  fin_cases a
  · have := K ![1, 0]
    simp only [spl] at this
    change _ = (0 : k.Carrier) at this
    simp at this
    have := mul_left_cancel₀ hc0 (sub_eq_zero.mp this)
    exact this
  · have := K ![1, 1]
    simp only [spl] at this
    change _ = (0 : k.Carrier) at this
    simp at this
    exact mul_left_cancel₀ hc0 (sub_eq_zero.mp this)

end P4d

end OMA.X92307

namespace OMA.X92307
open OMA.S_mo_92307

section P4e
variable (k : FieldCharNe3) (F : FrobAlg2 k)
  (hm : ∀ a b r : Fin 2, F.mulC a b r = if a.val + b.val = r.val then 1 else 0)
  (c : k.Carrier) (hc : ∀ r a b : Fin 2, F.comulC r a b = if a.val + b.val = r.val + 1 then c else 0)
  (hc0 : c ≠ 0)
include hm hc hc0

noncomputable def GH1 (E : Fin 2 → k.Carrier) (p q : Fin 2) : k.Carrier :=
  if p = 0 then (if q = 0 then E 0 else E 1) else 0

theorem hopfH1 : ∀ x y : CubeHSucc k F hopfCube 0, x = y := by
  intro x y
  induction x using Quot.ind with
  | mk a =>
  induction y using Quot.ind with
  | mk b =>
  apply Quot.sound
  have ka := ker1 k F c hc hc0 a.val a.property
  have kb := ker1 k F c hc hc0 b.val b.property
  refine ⟨coch0 k (GH1 k (fun r => a.val ![true, false] rfl (fun _ => r) - b.val ![true, false] rfl (fun _ => r))), ?_⟩
  funext w hw
  rcases hw_cases w with ⟨rfl, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h2⟩
  · exact absurd (h2.symm.trans hw) (by decide)
  · refine funext fun (s : Fin 1 → Fin 2) => ?_
    refine Eq.trans ?_ (d0_val_tf k F hm _ hw s).symm
    obtain ⟨r, rfl⟩ : ∃ r, s = fun _ => r := ⟨s 0, state1 s⟩
    show a.val ![true, false] rfl (fun _ => r) + -(b.val ![true, false] rfl (fun _ => r)) =
      if r = 0 then GH1 k _ 0 0 else GH1 k _ 0 1 + GH1 k _ 1 0
    fin_cases r <;> simp [GH1] <;> ring
  · refine funext fun (s : Fin 1 → Fin 2) => ?_
    refine Eq.trans ?_ (d0_val_ft k F hm _ hw s).symm
    obtain ⟨r, rfl⟩ : ∃ r, s = fun _ => r := ⟨s 0, state1 s⟩
    show a.val ![false, true] rfl (fun _ => r) + -(b.val ![false, true] rfl (fun _ => r)) =
      if r = 0 then GH1 k _ 0 0 else GH1 k _ 0 1 + GH1 k _ 1 0
    have e1 := ka r
    have e2 := kb r
    fin_cases r <;> simp [GH1] at e1 e2 ⊢ <;> linear_combination e1 - e2
  · exact absurd (h2.symm.trans hw) (by decide)

noncomputable def G2v (v : Fin 2 → k.Carrier) (p q : Fin 2) : k.Carrier :=
  if p = 0 then (if q = 0 then v 0 else v 1) else 0

omit hm hc hc0 in
def coch2 (G : Fin 2 → Fin 2 → k.Carrier) : CubeCochain k hopfCube 2 :=
  fun w h s => G (s ⟨0, circ_pos w⟩) (s ⟨1, circ_two w (w2_c w h)⟩)

omit hm hc hc0 in
lemma coch2_closed (G : Fin 2 → Fin 2 → k.Carrier) :
    cubeDiff k F hopfCube 2 (coch2 k G) = cubeCochainZero k hopfCube 3 := by
  funext w h
  exfalso
  rcases hw_cases w with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    exact absurd (h2.symm.trans h) (by decide)

noncomputable def gam1 (X : StateSpace k 2) : CubeCochain k hopfCube 1 :=
  fun (w : Fin 2 → Bool) _ s => if w 0 = false then (if s ⟨0, circ_pos w⟩ = 0 then -(X ![1, 0]) * c⁻¹ else -(X ![1, 1]) * c⁻¹) else 0

theorem hopfH2 : ∃ (f : CubeHSucc k F hopfCube 1 → (Fin 2 → k.Carrier))
    (g : (Fin 2 → k.Carrier) → CubeHSucc k F hopfCube 1), (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v) := by
  refine ⟨Quot.lift (fun x => ![x.val ![true, true] rfl ![0, 0],
      x.val ![true, true] rfl ![0, 1] - x.val ![true, true] rfl ![1, 0]]) ?_,
    fun v => Quot.mk _ ⟨coch2 k (G2v k v), coch2_closed k F _⟩, ?_, ?_⟩
  · rintro a b ⟨γ, hγ⟩
    have K := fun (s : Fin 2 → Fin 2) =>
      (congrFun (congrFun (congrFun hγ ![true, true]) rfl) s).trans (d1_val k F c hc γ rfl s)
    have K00 := K ![0, 0]
    have K01 := K ![0, 1]
    have K10 := K ![1, 0]
    simp only [spl] at K00 K01 K10
    change a.val ![true, true] rfl ![0, 0] + -(b.val ![true, true] rfl ![0, 0]) = _ at K00
    change a.val ![true, true] rfl ![0, 1] + -(b.val ![true, true] rfl ![0, 1]) = _ at K01
    change a.val ![true, true] rfl ![1, 0] + -(b.val ![true, true] rfl ![1, 0]) = _ at K10
    simp at K00 K01 K10
    funext i
    fin_cases i
    · show a.val ![true, true] rfl ![0, 0] = b.val ![true, true] rfl ![0, 0]
      linear_combination K00
    · show a.val ![true, true] rfl ![0, 1] - a.val ![true, true] rfl ![1, 0] =
        b.val ![true, true] rfl ![0, 1] - b.val ![true, true] rfl ![1, 0]
      linear_combination K01 - K10
  · intro x
    induction x using Quot.ind with
    | mk a =>
    apply Quot.sound
    refine ⟨gam1 k c (a.val ![true, true] rfl), ?_⟩
    funext w hw
    obtain rfl := w2_eq w hw
    refine funext fun (s : Fin 2 → Fin 2) => ?_
    refine Eq.trans ?_ (d1_val k F c hc _ hw s).symm
    obtain ⟨p, q, rfl⟩ : ∃ p q, s = ![p, q] := ⟨s 0, s 1, state2 s⟩
    show G2v k ![a.val ![true, true] rfl ![0, 0],
        a.val ![true, true] rfl ![0, 1] - a.val ![true, true] rfl ![1, 0]] p q
        + -(a.val ![true, true] rfl ![p, q]) = spl k c (gam1 k c (a.val ![true, true] rfl) ![false, true] rfl) p q
          - spl k c (gam1 k c (a.val ![true, true] rfl) ![true, false] rfl) p q
    fin_cases p <;> fin_cases q <;> simp [G2v, spl, gam1] <;> field_simp <;> ring
  · intro v; funext i; fin_cases i
    · show G2v k v 0 0 = v 0; simp [G2v]
    · show G2v k v 0 1 - G2v k v 1 0 = v 1; simp [G2v]

end P4e

section P4u
variable (k : FieldCharNe3) (F : FrobAlg2 k)

theorem unknotH0 : ∃ (f : CubeH0 k F unknotCube → (Fin 2 → k.Carrier))
    (g : (Fin 2 → k.Carrier) → CubeH0 k F unknotCube), (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v) := by
  refine ⟨fun x a => x.val (fun _ => false) rfl (fun _ => a),
    fun v => ⟨fun _ _ s => v (s ⟨0, Nat.zero_lt_one⟩), by funext w hw s; rfl⟩, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext w h s
    obtain rfl : w = fun _ => false := funext fun i => i.elim0
    show x.val _ rfl (fun _ => s ⟨0, Nat.zero_lt_one⟩) = x.val _ rfl s
    have hs : (fun _ => s ⟨0, Nat.zero_lt_one⟩) = s := funext fun i =>
      congrArg s (Fin.ext (by have := i.isLt; change i.val < 1 at this; show 0 = i.val; omega))
    exact congrArg (x.val (fun _ => false) rfl) hs
  · intro v; rfl

end P4u

end OMA.X92307

theorem OMA.solution : type_of% @OMA.S_mo_92307.main := by
  refine ⟨fun k => ⟨OMA.X92307.part1a k, OMA.X92307.part1b k, OMA.X92307.part1c k, OMA.X92307.part1d k⟩,
    fun k => ⟨OMA.X92307.part2a k, OMA.X92307.part2b k, OMA.X92307.kr_frob k, OMA.X92307.kh_frob k,
      ⟨OMA.X92307.krkhIso k⟩⟩,
    fun k F1 F2 φ D => ⟨?_, ?_, fun r α => OMA.X92307.cube_nat F1 F2 φ D r α⟩, ?_⟩
  · intro r α
    funext v hv
    refine OMA.X92307.tp_comp φ.mat φ.invMat (fun a c => ?_) (α v hv)
    have := φ.left_inv a c
    simpa only [OMA.X92307.finSum_eq, OMA.X92307.kmul, OMA.X92307.kone, OMA.X92307.kzero] using this
  · intro r β
    funext v hv
    refine OMA.X92307.tp_comp φ.invMat φ.mat (fun a c => ?_) (β v hv)
    have := φ.right_inv a c
    simpa only [OMA.X92307.finSum_eq, OMA.X92307.kmul, OMA.X92307.kone, OMA.X92307.kzero] using this
  · have hmK : ∀ a b r : Fin 2, (OMA.S_mo_92307.krFrobAlg OMA.S_mo_92307.F5Field).mulC a b r =
        if a.val + b.val = r.val then 1 else 0 := fun _ _ _ => rfl
    have hmH : ∀ a b r : Fin 2, (OMA.S_mo_92307.khFrobAlg OMA.S_mo_92307.F5Field).mulC a b r =
        if a.val + b.val = r.val then 1 else 0 := fun _ _ _ => rfl
    have hcK : ∀ r a b : Fin 2, (OMA.S_mo_92307.krFrobAlg OMA.S_mo_92307.F5Field).comulC r a b =
        if a.val + b.val = r.val + 1 then OMA.S_mo_92307.fieldThree OMA.S_mo_92307.F5Field else 0 :=
      fun _ _ _ => rfl
    have hcH : ∀ r a b : Fin 2, (OMA.S_mo_92307.khFrobAlg OMA.S_mo_92307.F5Field).comulC r a b =
        if a.val + b.val = r.val + 1 then 1 else 0 := fun _ _ _ => rfl
    have h3 : OMA.S_mo_92307.fieldThree OMA.S_mo_92307.F5Field ≠ 0 :=
      OMA.S_mo_92307.F5Field.three_ne_zero
    have h1 : (1 : OMA.S_mo_92307.F5Field.Carrier) ≠ 0 := one_ne_zero
    exact ⟨OMA.X92307.unknotH0 _ _, OMA.X92307.unknotH0 _ _,
      OMA.X92307.hopf_d1d0 _ _ hmK _ hcK, OMA.X92307.hopf_d1d0 _ _ hmH _ hcH,
      OMA.X92307.hopfH0 _ _ hmK, OMA.X92307.hopfH1 _ _ hmK _ hcK h3, OMA.X92307.hopfH2 _ _ hmK _ hcK h3,
      OMA.X92307.hopfH0 _ _ hmH, OMA.X92307.hopfH1 _ _ hmH _ hcH h1, OMA.X92307.hopfH2 _ _ hmH _ hcH h1⟩
