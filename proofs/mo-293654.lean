import OMAStatements.S_mo_293654

open scoped BigOperators

namespace OMA.S_mo_293654

variable {A : Type*} [Ring A]

private def SlotAdd (f : List A → ℂ) : Prop :=
  ∀ (p q : List A) (a c : A),
    f (p ++ (-(a+c)) :: q) = -f (p ++ a :: q) - f (p ++ c :: q)

private lemma eval_slot [Algebra ℂ A] {k : ℕ}
    (φ : MultilinearMap ℂ (fun _ : Fin k => A) ℂ) : SlotAdd (eval φ) := by
  intro p q a c
  by_cases h : p.length + (q.length + 1) = k
  · have hlen (x : A) : (p ++ x :: q).length = k := by simpa [Nat.add_comm] using h
    let i : Fin k := ⟨p.length, by omega⟩
    let v : Fin k → A := fun j => (p ++ a :: q)[j.val]'(by rw [hlen]; exact j.isLt)
    have hv (x : A) : (fun j : Fin k => (p ++ x :: q)[j.val]'(by rw [hlen]; exact j.isLt)) =
        Function.update v i x := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, List.getElem_append_right (by simp [i])]
        simp [i]
      · rw [Function.update_of_ne hj]
        change (p ++ x :: q)[j.val]'(by rw [hlen]; exact j.isLt) =
          (p ++ a :: q)[j.val]'(by rw [hlen]; exact j.isLt)
        have hne : j.val ≠ p.length := fun he => hj (Fin.ext he)
        by_cases hj' : j.val < p.length
        · simp only [List.getElem_append_left hj']
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have ht : 1 ≤ j.val - p.length := by omega
          obtain ⟨t, ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val - p.length ≠ 0)
          simp [ht']
    simp only [eval, hlen, dite_true, hv]
    change φ.toLinearMap v i (-(a+c)) = -φ.toLinearMap v i a - φ.toLinearMap v i c
    rw [map_neg, map_add, neg_add_rev, sub_eq_add_neg, add_comm]
  · simp [eval, h]

private lemma aux_slot_prefix {f : List A → ℂ} (hf : SlotAdd f)
    (p q : List A) (a c : A) (l : List A) :
    bPrimeAux f (p ++ (-(a+c)) :: q) l =
      -bPrimeAux f (p ++ a :: q) l - bPrimeAux f (p ++ c :: q) l := by
  induction l generalizing q with
  | nil => simp [bPrimeAux]
  | cons x l ih =>
    cases l with
    | nil => simp [bPrimeAux]
    | cons y t =>
      simp only [bPrimeAux]
      have h₀ := hf p (q ++ (x*y) :: t) a c
      have h₁ := ih (q ++ [x])
      simp only [List.append_assoc, List.cons_append] at h₀ h₁ ⊢
      rw [h₀, h₁]
      ring

private lemma aux_slot_suffix {f : List A → ℂ} (hf : SlotAdd f)
    (p q r : List A) (a c : A) :
    bPrimeAux f p (q ++ (-(a+c)) :: r) =
      -bPrimeAux f p (q ++ a :: r) - bPrimeAux f p (q ++ c :: r) := by
  induction q generalizing p with
  | nil =>
    cases r with
    | nil => simp [bPrimeAux]
    | cons y t =>
      simp only [List.nil_append, bPrimeAux, neg_mul, add_mul]
      have h₁ := aux_slot_prefix hf p [] a c (y :: t)
      rw [hf p t (a*y) (c*y)]
      rw [h₁]
      ring
  | cons x q ih =>
    cases q with
    | nil =>
      simp only [List.singleton_append, bPrimeAux, mul_neg, mul_add]
      rw [hf p r (x*a) (x*c)]
      have := ih (p ++ [x])
      simp only [List.nil_append] at this
      rw [this]
      ring
    | cons y t =>
      simp only [List.cons_append, bPrimeAux]
      have h₀ := hf (p ++ (x*y) :: t) r a c
      have h₁ := ih (p ++ [x])
      simp only [List.append_assoc, List.cons_append] at h₀ h₁
      rw [h₀, h₁]
      ring

private lemma bPrime_slot {f : List A → ℂ} (hf : SlotAdd f) : SlotAdd (bPrime f) :=
  aux_slot_suffix hf []

private lemma reverse_slot {f : List A → ℂ} (hf : SlotAdd f) :
    SlotAdd (fun l => f l.reverse) := by
  intro p q a c
  simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using
    hf q.reverse p.reverse a c

private lemma rotate_slot {f : List A → ℂ} (hf : SlotAdd f) (i : ℕ) :
    SlotAdd (fun l => f (l.rotate i)) := by
  intro p q a c
  let j := i % (p.length + (q.length + 1))
  have hj : j < p.length + (q.length + 1) := Nat.mod_lt _ (by omega)
  have hl (x : A) :
      (p ++ x :: q).rotate i = (p ++ x :: q).drop j ++ (p ++ x :: q).take j := by
    rw [List.rotate_eq_drop_append_take_mod]
    simp [j]
  simp only [hl]
  by_cases h : j ≤ p.length
  · simp only [List.drop_append_of_le_length h, List.take_append_of_le_length h,
      List.append_assoc, List.cons_append]
    exact hf (p.drop j) (q ++ p.take j) a c
  · have hle : p.length ≤ j := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - p.length ≠ 0)
    simp only [List.drop_append, List.take_append, List.drop_of_length_le hle,
      List.take_of_length_le hle, List.nil_append, hd, List.drop_succ_cons, List.take_succ_cons]
    simpa only [List.append_assoc, List.cons_append] using
      hf (q.drop d ++ p) (q.take d) a c

private lemma weighted_slot {g : List A → ℂ} (hg : SlotAdd g) :
    SlotAdd (weighted g) := by
  intro p q a c
  simp only [weighted, List.length_append, List.length_cons]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := reverse_slot (rotate_slot (reverse_slot hg) i) p q a c
  change g (rotateRight (p ++ (-(a+c)) :: q) i) =
    -g (rotateRight (p ++ a :: q) i) - g (rotateRight (p ++ c :: q) i) at h
  rw [h]
  ring

omit [Ring A] in
private lemma rotate_right_length (l : List A) (i : ℕ) :
    (rotateRight l i).length = l.length := by simp [rotateRight]

omit [Ring A] in
private lemma rotate_right_comp (l : List A) (i j : ℕ) :
    rotateRight (rotateRight l i) j = rotateRight l (i+j) := by simp [rotateRight]

omit [Ring A] in
private lemma rotate_right_full (l : List A) :
    rotateRight l l.length = l := by
  unfold rotateRight
  rw [← (List.length_reverse (as := l)), List.rotate_length, List.reverse_reverse]

omit [Ring A] in
private lemma rotate_right_zero (l : List A) :
    rotateRight l 0 = l := by simp [rotateRight]

omit [Ring A] in
private lemma rotate_right_end (p : List A) (a : A) :
    rotateRight (p ++ [a]) 1 = a :: p := by
  simp [rotateRight, List.reverse_append, List.rotate_cons_succ]

private lemma lastD_split {l : List A} (h : l ≠ []) :
    l.dropLast ++ [l.getLastD 0] = l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.dropLast_append_getLast h

private def Adjacent (l : List A) : Prop :=
  l.IsChain (fun a c => a*c = -(a+c))

private lemma adjacent_boundary {f : List A → ℂ} (hf : SlotAdd f)
    (p : List A) {l : List A} (hl : l ≠ []) (h : Adjacent l) :
    bPrimeAux f p l = -f (p ++ l.tail) +
      (-1 : ℂ) ^ (l.length - 1) * f (p ++ l.dropLast) := by
  induction l generalizing p with
  | nil => exact (hl rfl).elim
  | cons a l ih =>
    cases l with
    | nil => simp [bPrimeAux]
    | cons c t =>
      have hh := List.isChain_cons_cons.mp h
      have ht := ih (p ++ [a]) (by simp) hh.2
      simp only [List.tail_cons, List.length_cons, Nat.add_sub_cancel, List.append_assoc,
        List.singleton_append] at ht
      simp only [bPrimeAux, hh.1, List.tail_cons, List.length_cons, Nat.add_sub_cancel,
        List.dropLast_cons_cons, pow_succ]
      rw [hf p t a c, ht]
      ring

omit [Ring A] in
private lemma weighted_difference (g : List A → ℂ) (l : List A) (hl : 0 < l.length) :
    weighted g l - weighted g (rotateRight l 1) =
      (∑ i ∈ Finset.range l.length, g (rotateRight l i)) - (l.length : ℂ) * g l := by
  let m := l.length - 1
  have hm : l.length = m+1 := by dsimp [m]; omega
  simp only [weighted, rotate_right_length, rotate_right_comp, Nat.add_comm 1]
  rw [hm, Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ',
    rotate_right_zero]
  have hh : rotateRight l (m+1) = l := hm ▸ rotate_right_full l
  rw [hh, Nat.cast_succ, Nat.cast_zero, zero_add]
  simp only [Nat.cast_succ, add_mul]
  rw [Finset.sum_add_distrib]
  simp only [one_mul]
  ring

omit [Ring A] in
/-- For an even number of slots, moving a prefix to the end contributes one minus sign
per entry in the prefix. -/
private lemma move_prefix {f : List A → ℂ} {k : ℕ}
    (hf : ∀ l : List A, l.length = k → f (rotateRight l 1) = -f l)
    (p q : List A) (hlen : p.length + q.length = k) :
    f (p ++ q) = (-1 : ℂ) ^ p.length * f (q ++ p) := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
    have hl : ((p ++ q) ++ [a]).length = k := by simp at hlen ⊢; omega
    have ha := hf ((p ++ q) ++ [a]) hl
    rw [rotate_right_end] at ha
    have hp := ih (q ++ [a]) (by simp; simp at hlen; omega)
    simp only [List.append_assoc] at ha
    rw [List.cons_append, ha, hp]
    simp only [List.length_cons, pow_succ, List.append_assoc, List.singleton_append]
    ring

private def edge {A : Type*} [Ring A] (f : List A → ℂ) : List A → ℂ
  | a :: c :: t => f ((a*c) :: t)
  | _ => 0

private def edgeAt (f : List A → ℂ) (p l : List A) (i : ℕ) : ℂ :=
  match l.drop i with
  | a :: c :: t => f ((a*c) :: (t ++ p ++ l.take i))
  | _ => 0

private lemma boundary_edges {f : List A → ℂ} {k : ℕ}
    (hf : ∀ l : List A, l.length = k → f (rotateRight l 1) = -f l)
    (p l : List A) (hlen : p.length + l.length = k + 1) :
    bPrimeAux f p l =
      (-1 : ℂ)^p.length * ∑ i ∈ Finset.range (l.length-1), edgeAt f p l i := by
  induction l generalizing p with
  | nil => simp [bPrimeAux]
  | cons a l ih =>
    cases l with
    | nil => simp [bPrimeAux]
    | cons c t =>
      have hp := move_prefix hf p ((a*c)::t) (by simp at hlen ⊢; omega)
      have ht := ih (p ++ [a]) (by simp at hlen ⊢; omega)
      simp only [bPrimeAux, hp, ht, List.length_append, List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      have hs :
          (∑ i ∈ Finset.range t.length, edgeAt f (p ++ [a]) (c :: t) i) =
            ∑ i ∈ Finset.range t.length, edgeAt f p (a :: c :: t) (i+1) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [edgeAt, List.drop_succ_cons, List.take_succ_cons]
        split <;> simp [List.append_assoc]
      rw [hs]
      simp only [edgeAt, List.drop_zero, List.take_zero, List.append_nil,
        List.cons_append, List.length_nil, pow_succ]
      ring

private lemma edge_at_rotate (f : List A → ℂ) (l : List A) (i : ℕ)
    (hi : i + 1 < l.length) :
    edgeAt f [] l i = edge f (l.rotate i) := by
  rw [List.rotate_eq_drop_append_take (by omega)]
  have hlen : 2 ≤ (l.drop i).length := by rw [List.length_drop]; omega
  unfold edgeAt
  cases h : l.drop i with
  | nil => simp [h] at hlen
  | cons a s =>
    cases s with
    | nil => simp [h] at hlen
    | cons c t => simp [edge]

private lemma boundary_wrap (f : List A → ℂ) (l : List A) (hlen : 2 ≤ l.length) :
    b f l = bPrime f l + (-1 : ℂ)^(l.length - 1) * edge f (rotateRight l 1) := by
  cases l with
  | nil => simp at hlen
  | cons a s =>
    cases s with
    | nil => simp at hlen
    | cons c t =>
      have hrot : rotateRight (a :: c :: t) 1 =
          (c :: t).getLastD 0 :: a :: (c :: t).dropLast := by
        have hsplit := lastD_split (l := c::t) (by simp)
        conv_lhs => rw [← hsplit]
        exact rotate_right_end (a :: (c :: t).dropLast) ((c :: t).getLastD 0)
      simp only [b, hrot, List.length_cons, Nat.add_sub_cancel, edge]

omit [Ring A] in
private lemma rotate_right_succ_eq (l : List A) (i : ℕ) (hi : i < l.length) :
    rotateRight l (i+1) = l.rotate (l.length - 1 - i) := by
  simp only [rotateRight, List.rotate_reverse, List.reverse_reverse]
  by_cases hs : i+1 < l.length
  · rw [Nat.mod_eq_of_lt hs, Nat.sub_sub, Nat.add_comm 1 i]
  · have hh : i+1 = l.length := by omega
    rw [hh, Nat.mod_self, Nat.sub_zero, List.rotate_length]
    have hz : l.length - 1 - i = 0 := by omega
    simp [hz]

private lemma pow_neg_even (n : ℕ) : (-1 : ℂ) ^ (2*n) = 1 := by
  rw [pow_mul]
  norm_num

private lemma pow_neg_odd (n : ℕ) : (-1 : ℂ) ^ (2*n+1) = -1 := by
  rw [pow_succ, pow_neg_even, one_mul]

private lemma odd_boundary_edges {f : List A → ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ l : List A, l.length = 2*n → f (rotateRight l 1) = -f l)
    (l : List A) (hlen : l.length = 2*n+1) :
    b f l = ∑ i ∈ Finset.range l.length, edge f (l.rotate i) := by
  have hpred : l.length - 1 = 2*n := by omega
  have hb := boundary_edges hf [] l (by simpa using hlen)
  simp only [bPrime, boundary_wrap f l (by omega), hpred, pow_neg_even, one_mul]
  simp only [List.length_nil, pow_zero, one_mul, hpred] at hb
  rw [hb, hlen, Finset.sum_range_succ]
  have hrot := rotate_right_succ_eq l 0 (by omega)
  rw [Nat.zero_add, Nat.sub_zero, hpred] at hrot
  rw [hrot]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  exact edge_at_rotate f l i (by omega)

private lemma norm_boundary_zero {f : List A → ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hf : IsCyclicCocycle (2*n) f) (l : List A) (hlen : l.length = 2*n+1) :
    (∑ i ∈ Finset.range l.length, bPrime f (rotateRight l i)) = 0 := by
  have hsign : (-1 : ℂ)^(2*n-1) = -1 := by
    rw [show 2*n-1 = 2*(n-1)+1 by omega, pow_neg_odd]
  have hcyc : ∀ l : List A, l.length = 2*n → f (rotateRight l 1) = -f l := by
    intro t ht
    simpa [hsign] using hf.1 t ht
  have hterm (i : ℕ) (hi : i ∈ Finset.range l.length) :
      bPrime f (rotateRight l i) = -edge f (l.rotate (l.length-1-i)) := by
    have hlen' : (rotateRight l i).length = 2*n+1 := (rotate_right_length l i).trans hlen
    have hh := hf.2 (rotateRight l i) hlen'
    rw [boundary_wrap f _ (by omega), rotate_right_length, hlen, Nat.add_sub_cancel,
      pow_neg_even, one_mul, rotate_right_comp, rotate_right_succ_eq l i
        (Finset.mem_range.mp hi)] at hh
    linear_combination hh
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
    Finset.sum_range_reflect (fun i => edge f (l.rotate i)) l.length,
    ← odd_boundary_edges hn hcyc l hlen, hf.2 l hlen, neg_zero]

omit [Ring A] in
private lemma alternating_length (x y : A) (j : ℕ) :
    (alternating x y j).length = j := by
  induction j generalizing x y with
  | zero => rfl
  | succ j ih => simp [alternating, ih]

omit [Ring A] in
private lemma alternating_end (x y : A) (n : ℕ) :
    alternating x y (2*n+1) = alternating x y (2*n) ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, show 2*(n+1) = (2*n)+1+1 by omega]
    change x :: y :: alternating x y (2*n+1) =
      x :: y :: (alternating x y (2*n) ++ [x])
    rw [ih]

private lemma alternating_adjacent (x y : A)
    (hxy : x*y = -(x+y)) (hyx : y*x = -(y+x)) (j : ℕ) :
    Adjacent (alternating x y j) := by
  induction j generalizing x y with
  | zero => simp [Adjacent, alternating]
  | succ j ih =>
    cases j with
    | zero => simp [Adjacent, alternating]
    | succ j =>
      exact List.isChain_cons_cons.mpr ⟨hxy, ih y x hyx hxy⟩

omit [Ring A] in
private lemma alternating_rotate (x y : A) (n : ℕ) (hn : 1 ≤ n) :
    rotateRight (alternating y x (2*n)) 1 = alternating x y (2*n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2*(m+1) = (2*m+1)+1 by omega]
  change rotateRight (y :: alternating x y (2*m+1)) 1 = x :: y :: alternating x y (2*m)
  rw [alternating_end, ← List.cons_append, rotate_right_end]

private lemma odd_alternating_bPrime {f : List A → ℂ} (hf : SlotAdd f)
    {x y : A} (hxy : x*y = -(x+y)) (hyx : y*x = -(y+x))
    {n : ℕ} (hn : 1 ≤ n) (hc : IsCyclicCocycle (2*n) f) :
    bPrime f (alternating y x (2*n+1)) = -2 * f (alternating x y (2*n)) := by
  have hcyc := hc.1 (alternating y x (2*n)) (alternating_length _ _ _)
  have hsign : (-1 : ℂ)^(2*n-1) = -1 := by
    rw [show 2*n-1 = 2*(n-1)+1 by omega, pow_neg_odd]
  rw [alternating_rotate x y n hn, hsign, neg_one_mul] at hcyc
  have hl : alternating y x (2*n+1) ≠ [] := by simp [alternating]
  unfold bPrime
  rw [adjacent_boundary hf _ hl (alternating_adjacent y x hyx hxy _),
    alternating_length, Nat.add_sub_cancel, pow_neg_even, one_mul]
  simp only [List.nil_append]
  have hd : (alternating y x (2*n+1)).dropLast = alternating y x (2*n) := by
    rw [alternating_end, List.dropLast_concat]
  rw [hd]
  change -f (alternating x y (2*n)) + f (alternating y x (2*n)) =
    -2 * f (alternating x y (2*n))
  linear_combination hcyc

private lemma even_alternating_b {g : List A → ℂ} (hg : SlotAdd g)
    {x y : A} (hxy : x*y = -(x+y)) (hyx : y*x = -(y+x)) (n : ℕ) :
    b g (alternating x y (2*(n+1))) =
      g (rotateRight (alternating y x (2*n+1)) 1) - g (alternating y x (2*n+1)) := by
  let z := alternating y x (2*n+1)
  let t := alternating y x (2*n)
  have hz : z = t ++ [y] := alternating_end y x n
  have hlen : (x::z).length = 2*n+2 := by simp [z, alternating_length]
  have hsign : (-1 : ℂ)^((x::z).length-1) = -1 := by
    rw [show (x::z).length-1 = 2*n+1 by omega, pow_neg_odd]
  have hac : Adjacent (x::z) := alternating_adjacent x y hxy hyx ((2*n+1)+1)
  have hdr : (x::z).dropLast = x :: t := by
    rw [hz, ← List.cons_append, List.dropLast_concat]
  have hr : rotateRight (x::z) 1 = y :: x :: t := by
    rw [hz, ← List.cons_append, rotate_right_end]
  have hrz : rotateRight z 1 = y :: t := by rw [hz, rotate_right_end]
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  change b g (x::z) = g (rotateRight z 1) - g z
  rw [boundary_wrap g _ (by omega), hsign, hr, hrz]
  unfold bPrime
  rw [adjacent_boundary hg [] (by simp) hac, hsign, hdr]
  simp only [edge, hyx, List.nil_append, List.tail_cons, neg_one_mul]
  have hslot := hg [] t y x
  simp only [List.nil_append] at hslot
  rw [hslot]
  ring

private lemma periodicity_alternating {f : List A → ℂ} (hf : SlotAdd f)
    {x y : A} (hxy : x*y = -(x+y)) (hyx : y*x = -(y+x))
    {n : ℕ} (hn : 1 ≤ n) (hc : IsCyclicCocycle (2*n) f) :
    periodicity f (alternating x y (2*(n+1))) =
      (2*(2*(n : ℂ)+1)) * f (alternating x y (2*n)) := by
  unfold periodicity
  rw [even_alternating_b (weighted_slot (bPrime_slot hf)) hxy hyx, neg_sub,
    weighted_difference _ _ (by rw [alternating_length]; omega),
    norm_boundary_zero hn hc _ (alternating_length _ _ _),
    odd_alternating_bPrime hf hxy hyx hn hc, alternating_length]
  push_cast
  ring

private lemma coefficient_succ (n : ℕ) :
    coefficient n = coefficient (n+1) * (2*(2*(n : ℂ)+1)) := by
  have hfactor (i : ℕ) : (i : ℂ) + 1/2 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    rw [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
    have hh : (1/2 : ℂ).re = 1/2 := by norm_num [Complex.div_re]
    rw [hh] at hr
    have hpos : 0 < (i : ℝ) + 1/2 := by positivity
    linarith
  have hprod : (∏ i ∈ Finset.range n, ((i : ℂ)+1/2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hfactor i)
  simp only [coefficient, Finset.prod_range_succ]
  rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, pow_add (2 : ℂ) (2*n+1) 2]
  let p : ℂ := ∏ i ∈ Finset.range n, ((i : ℂ)+1/2)
  let t : ℂ := (2 : ℂ) ^ (2*n+1)
  let q : ℂ := (n : ℂ) + 1/2
  change (1/t)/p = (1/(t * (2 : ℂ)^2))/(p*q) * (2*(2*(n : ℂ)+1))
  have hp : p ≠ 0 := hprod
  have ht : t ≠ 0 := pow_ne_zero _ (by norm_num)
  have hq : q ≠ 0 := hfactor n
  field_simp [ht, hp, hq]
  dsimp only [q]
  ring

end OMA.S_mo_293654

open OMA.S_mo_293654 in
theorem OMA.solution : type_of% @OMA.S_mo_293654.main := by
  intro A _ _ n hn φ hφ u
  let x : A := (↑(u⁻¹) : A) - 1
  let y : A := (↑u : A) - 1
  have hxy : x*y = -(x+y) := by
    dsimp [x, y]
    have hu : (↑(u⁻¹) : A) * ↑u = 1 := Units.inv_mul u
    noncomm_ring [hu]
  have hyx : y*x = -(y+x) := by
    dsimp [x, y]
    have hu : (↑u : A) * ↑(u⁻¹) = 1 := Units.mul_inv u
    noncomm_ring [hu]
  unfold pairing
  rw [periodicity_alternating (eval_slot φ) hxy hyx hn hφ, coefficient_succ n, mul_assoc]
