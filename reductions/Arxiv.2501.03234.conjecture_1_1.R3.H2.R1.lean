import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R3

-- Reduction Arxiv.2501.03234.conjecture_1_1.R3.H2.R1 of step Arxiv.2501.03234.conjecture_1_1.R3.H2
-- Credit: @BeiningWu
-- Agent: codex
-- Model: gpt-6

/-!
# Reciprocal pairs for the odd denominators

For p = 2n+1, use the triangle 1 ≤ i,s ≤ n, i+s > n. The sign of the
least residue i/s modulo p is +1 on odd residues and -1 on even residues.
Doubling indices and folding as in the parent reduction converts the
sum of signs into twice the odd-denominator sum plus the diagonal count.

Transposition pairs i/s with its inverse s/i. Opposite signs cancel.
Thus the original odd-denominator sum equals the count of odd-odd pairs
minus the count of even-even pairs, keeping just i < s in the triangle.
The two steps bound the excess of even-even pairs for p = 4m+1 and p = 4m+3,
respectively. Each allows a deficit of m.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H2_R1
open Finset
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R3 (pair_denom fold_arithmetic)

def H1 : Prop := ∀ m : ℕ, (4*m+1).Prime →
  let n := 2*m
  let p := 2*n+1
  let r (i s : ℕ) := ((i : ZMod p)*(s : ZMod p)⁻¹).val
  let D := (Ico 1 (n+1) ×ˢ Ico 1 (n+1)).filter (fun x => x.1 < x.2 ∧ n < x.1+x.2)
  (D.filter (fun x => Even (r x.1 x.2) ∧ Even (r x.2 x.1))).card ≤
    (D.filter (fun x => Odd (r x.1 x.2) ∧ Odd (r x.2 x.1))).card + m

def H2 : Prop := ∀ m : ℕ, (4*m+3).Prime →
  let n := 2*m+1
  let p := 2*n+1
  let r (i s : ℕ) := ((i : ZMod p)*(s : ZMod p)⁻¹).val
  let D := (Ico 1 (n+1) ×ˢ Ico 1 (n+1)).filter (fun x => x.1 < x.2 ∧ n < x.1+x.2)
  (D.filter (fun x => Even (r x.1 x.2) ∧ Even (r x.2 x.1))).card ≤
    (D.filter (fun x => Odd (r x.1 x.2) ∧ Odd (r x.2 x.1))).card + m

lemma nz {p s : ℕ} (hs : 0 < s) (hsp : s < p) : (s:ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => (Nat.not_le.mpr hsp) (Nat.le_of_dvd hs h)

lemma image_perm {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hsp : s < p) (f : ℕ → ℤ) :
    (∑ i ∈ Ico 1 s, f i) = ∑ i ∈ Ico 1 s, f (p*i%s) := by
  have cop : s.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le.mpr hsp) (Nat.le_of_dvd hs h))).symm
  let g (i : ℕ) := p*i%s
  have inj : Set.InjOn g ↑(Ico 1 s) := by
    intro a ha b hb hh
    have c : p*a ≡ p*b [MOD s] := hh
    exact (c.cancel_left_of_coprime cop).eq_of_lt_of_lt (mem_Ico.mp ha).2 (mem_Ico.mp hb).2
  have e : (Ico 1 s).image g = Ico 1 s := by
    apply eq_of_subset_of_card_le _ (card_image_iff.mpr inj).ge
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
    refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_,Nat.mod_lt _ hs⟩
    intro hd
    exact (Nat.not_le.mpr hj₁) (Nat.le_of_dvd hj₀
      (cop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hd)))
  calc
    _ = ∑ i ∈ (Ico 1 s).image g, f i := by rw [e]
    _ = _ := sum_image inj

set_option maxHeartbeats 1200000 in
lemma upper_triangle {n : ℕ} (hp : (2*n+1).Prime) :
    (∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico (n+1-s) (n+1),
      (-1:ℤ)^((2*n+1) - ((i:ZMod (2*n+1))*(s:ZMod (2*n+1))⁻¹).val)) =
      2 * (∑ s ∈ (Ico 1 (n+1)).filter Odd, ∑ j ∈ Ico 1 s, (-1:ℤ)^((2*n+1)*j/s)) +
        (((n+1)/2:ℕ):ℤ) := by
  let F (p s : ℕ) : ℤ := ∑ j ∈ Ico 1 s, (-1 : ℤ)^(p*j/s)
  let E (p i s : ℕ) : ℤ := (-1:ℤ)^(p - ((i:ZMod p)*(s:ZMod p)⁻¹).val)
  have ratio_F {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hsp : s < p) :
      (∑ i ∈ Ico 1 s, E p i s) = F p s := by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [image_perm hp hs hsp (fun i => E p i s)]
    dsimp only [F]
    apply sum_congr rfl
    intro j hj
    obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
    have q₀ : 0 < p*j/s := Nat.div_pos (by nlinarith) hs
    have q₁ : p*j/s < p := (Nat.div_lt_iff_lt_mul hs).mpr (by nlinarith)
    have he : ((p*j%s:ℕ):ZMod p)+(s:ZMod p)*((p*j/s:ℕ):ZMod p) = 0 := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have val : ((p*j%s:ℕ):ZMod p)*(s:ZMod p)⁻¹ = ((p-p*j/s:ℕ):ZMod p) := by
      rw [Nat.cast_sub q₁.le, ZMod.natCast_self, zero_sub]
      rw [eq_neg_of_add_eq_zero_left he]
      have := nz hs hsp
      field_simp
    dsimp only [E]
    rw [val, ZMod.val_natCast_of_lt (by omega : p-p*j/s < p)]
    congr 1
    omega

  have double_ratio {p s i : ℕ} (hp : p.Prime) (ho : Odd p) (hi : 0 < i)
      (hsp : 2*s < p) (hs : 0 < s) (hip : 2*i < p) :
      E p (p-2*i) (2*s) = -E p i s := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hs' : (s:ZMod p) ≠ 0 := nz hs (by omega)
    have h₂ : (2:ZMod p) ≠ 0 := by exact_mod_cast nz (by decide : 0 < 2) (by omega : 2 < p)
    let z : ZMod p := (i:ZMod p)*(s:ZMod p)⁻¹
    have hz : z ≠ 0 := mul_ne_zero (nz hi (by omega)) (inv_ne_zero hs')
    let _ : NeZero z := ⟨hz⟩
    have e : ((p-2*i:ℕ):ZMod p)*((2*s:ℕ):ZMod p)⁻¹ = -z := by
      rw [Nat.cast_sub hip.le,ZMod.natCast_self,zero_sub]
      push_cast
      dsimp [z]
      field_simp
    dsimp only [E]
    rw [e, ZMod.val_neg_of_ne_zero]
    change (-1:ℤ)^(p-(p-z.val)) = -(-1:ℤ)^(p-z.val)
    have hz' := ZMod.val_lt z
    obtain ⟨n,rfl⟩ := ho
    have eq : ((2*n+1)-(2*n+1-z.val)) + 2*((2*n+1)-z.val) =
        ((2*n+1)-z.val) + 1 + 2*n := by omega
    have e' := congrArg (fun k : ℕ => (-1:ℤ)^k) eq
    simp [pow_add,pow_mul] at e'
    exact e'


  have ratio_even {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hsp : 2*s < p) (i : ℕ) :
      E p (2*i) (2*s) = E p i s := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hs' : (s:ZMod p) ≠ 0 := nz hs (by omega)
    have h₂ : (2:ZMod p) ≠ 0 := by exact_mod_cast nz (by decide : 0 < 2) (by omega : 2 < p)
    have e : ((2*i:ℕ):ZMod p)*((2*s:ℕ):ZMod p)⁻¹ = (i:ZMod p)*(s:ZMod p)⁻¹ := by
      push_cast
      field_simp
    dsimp only [E]
    rw [e]

  have row_top {s : ℕ} (hs' : s ∈ Ico 1 (n+1)) :
      (∑ i ∈ Ico (n+1-s) (n+1), E (2*n+1) i s) = F (2*n+1) s - F (2*n+1) (2*s) := by
    obtain ⟨hs,hsn⟩ := mem_Ico.mp hs'
    have he : (∑ i ∈ Ico 1 s, E (2*n+1) i s) =
        ∑ i ∈ (Ico 1 (2*s)).filter (fun i => ¬Odd i), E (2*n+1) i (2*s) := by
      refine sum_bij' (fun i _ => 2*i) (fun j _ => j/2) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_Ico] at hi; rw [mem_filter, mem_Ico, Nat.odd_iff]; omega
      · intro j hj; rw [mem_filter, mem_Ico, Nat.odd_iff] at hj; rw [mem_Ico]; omega
      · intro i hi; omega
      · intro j hj; rw [mem_filter, mem_Ico, Nat.odd_iff] at hj; omega
      · intro i hi; exact (ratio_even hp hs (by omega) i).symm
    have ho : (∑ i ∈ Ico (n+1-s) (n+1), -E (2*n+1) i s) =
        ∑ i ∈ (Ico 1 (2*s)).filter Odd, E (2*n+1) i (2*s) := by
      refine sum_bij' (fun i _ => 2*n+1-2*i) (fun j _ => (2*n+1-j)/2) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_Ico] at hi; rw [mem_filter, mem_Ico, Nat.odd_iff]; omega
      · intro j hj; rw [mem_filter, mem_Ico, Nat.odd_iff] at hj; rw [mem_Ico]; omega
      · intro i hi; rw [mem_Ico] at hi; omega
      · intro j hj; rw [mem_filter, mem_Ico, Nat.odd_iff] at hj; omega
      · intro i hi
        rw [mem_Ico] at hi
        exact (double_ratio hp ⟨n,rfl⟩ (by omega : 0 < i) (by omega) hs (by omega)).symm
    rw [sum_neg_distrib] at ho
    rw [← ratio_F hp hs (by omega), ← ratio_F hp (by omega : 0 < 2*s) (by omega)]
    rw [← sum_filter_add_sum_filter_not (Ico 1 (2*s)) Odd (fun i => E (2*n+1) i (2*s)), ← he, ← ho]
    ring
  change (∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico (n+1-s) (n+1), E (2*n+1) i s) =
      2 * (∑ s ∈ (Ico 1 (n+1)).filter Odd, F (2*n+1) s) + (((n+1)/2:ℕ):ℤ)
  have pair (r : ℕ) (hr : r ∈ Ico 1 (n+1)) :
      F (2*n+1) r + F (2*n+1) (2*n+1-r) = -1 := by
    obtain ⟨hr₀, hr₁⟩ := mem_Ico.mp hr
    exact pair_denom hp ⟨n,rfl⟩ hr₀ (by omega)
  have e := fold_arithmetic n (F (2*n+1)) pair
  rw [sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one, ← mul_sum] at e
  rw [sum_congr rfl (fun s hs => row_top hs), sum_sub_distrib]
  omega

lemma transpose_triangle (n : ℕ) (f : ℕ → ℕ → ℤ)
    (diag : ∀ s ∈ Ico 1 (n+1), f s s = 1) :
    let D := (Ico 1 (n+1) ×ˢ Ico 1 (n+1)).filter (fun x => x.1 < x.2 ∧ n < x.1+x.2)
    (∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico (n+1-s) (n+1), f i s) =
      (∑ x ∈ D, (f x.1 x.2 + f x.2 x.1)) + (((n+1)/2:ℕ):ℤ) := by
  intro D
  let T := (Ico 1 (n+1) ×ˢ Ico 1 (n+1)).filter (fun x => n < x.1+x.2)
  have tri : (∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico (n+1-s) (n+1), f i s) =
      ∑ x ∈ T, f x.1 x.2 := by
    dsimp only [T]
    rw [sum_filter, sum_product_right]
    apply sum_congr rfl
    intro s hs
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_Ico, mem_filter] at hs ⊢
    omega
  have up : T.filter (fun x => x.1 < x.2) = D := by
    ext x
    simp only [T, D, mem_filter]
    tauto
  have low : (∑ x ∈ T.filter (fun x => x.2 < x.1), f x.1 x.2) =
      ∑ x ∈ D, f x.2 x.1 := by
    refine sum_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [T, D, mem_filter, mem_product, mem_Ico, Prod.fst_swap, Prod.snd_swap] at hx ⊢
      omega
    · intro x hx
      simp only [T, D, mem_filter, mem_product, mem_Ico, Prod.fst_swap, Prod.snd_swap] at hx ⊢
      omega
    · intro x _; rfl
    · intro x _; rfl
    · intro x _; rfl
  have mid : (∑ x ∈ T.filter (fun x => x.1 = x.2), f x.1 x.2) =
      ∑ _k ∈ Ico (n/2+1) (n+1), (1 : ℤ) := by
    refine sum_bij' (fun x _ => x.1) (fun k _ => (k,k)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [T, mem_filter, mem_product, mem_Ico] at hx ⊢
      omega
    · intro k hk
      obtain ⟨lo,hi⟩ := mem_Ico.mp hk
      have hk' : k ∈ Ico 1 (n+1) := mem_Ico.mpr ⟨by omega,hi⟩
      have hk'' : n < k+k := by omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hk',hk'⟩,hk''⟩,rfl⟩
    · intro x hx
      exact Prod.ext rfl (mem_filter.mp hx).2
    · intro k _; rfl
    · intro x hx
      have hx₁ := (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
      rw [← (mem_filter.mp hx).2]
      exact diag _ hx₁
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    show n+1-(n/2+1) = (n+1)/2 by omega] at mid
  have split (x : ℕ × ℕ) :
      f x.1 x.2 = (if x.1 < x.2 then f x.1 x.2 else 0) +
        (if x.2 < x.1 then f x.1 x.2 else 0) +
        (if x.1 = x.2 then f x.1 x.2 else 0) := by
    split_ifs <;> omega
  rw [tri, sum_congr rfl (fun x _ => split x), sum_add_distrib, sum_add_distrib,
    ← sum_filter, ← sum_filter, ← sum_filter, up, low, mid, sum_add_distrib]

lemma reciprocal_count {n : ℕ} (hp : (2*n+1).Prime) :
  let p := 2*n+1
  let r (i s : ℕ) := ((i : ZMod p)*(s : ZMod p)⁻¹).val
  let D := (Ico 1 (n+1) ×ˢ Ico 1 (n+1)).filter (fun x => x.1 < x.2 ∧ n < x.1+x.2)
  (∑ s ∈ (Ico 1 (n+1)).filter Odd, ∑ j ∈ Ico 1 s, (-1:ℤ)^((2*n+1)*j/s)) =
    ((D.filter (fun x => Odd (r x.1 x.2) ∧ Odd (r x.2 x.1))).card : ℤ) -
    ((D.filter (fun x => Even (r x.1 x.2) ∧ Even (r x.2 x.1))).card : ℤ) := by
  intro p r D
  let f (i s : ℕ) := (-1:ℤ)^(p-r i s)
  let _ : Fact p.Prime := ⟨hp⟩
  have sign (i s : ℕ) : f i s = if Odd (r i s) then 1 else -1 := by
    have ht : r i s < p := ZMod.val_lt _
    have ho : Odd p := ⟨n,rfl⟩
    rw [Nat.odd_iff] at ho
    dsimp only [f]
    split_ifs with h
    · rw [Nat.odd_iff] at h
      exact (show Even (p-r i s) by rw [Nat.even_iff]; omega).neg_one_pow
    · rw [Nat.odd_iff] at h
      exact (show Odd (p-r i s) by rw [Nat.odd_iff]; omega).neg_one_pow
  have diag (s : ℕ) (hs : s ∈ Ico 1 (n+1)) : f s s = 1 := by
    obtain ⟨hs₀,hs₁⟩ := mem_Ico.mp hs
    have hne : (s:ZMod p) ≠ 0 := nz hs₀ (by dsimp [p]; omega)
    have one : (1:ZMod p).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt (by dsimp [p]; omega : 1 < p))
    have hval : r s s = 1 := by
      dsimp only [r]
      rw [mul_inv_cancel₀ hne, one]
    rw [sign, if_pos (show Odd (r s s) by rw [hval]; decide)]
  have pair (x : ℕ × ℕ) : f x.1 x.2 + f x.2 x.1 =
      (if Odd (r x.1 x.2) ∧ Odd (r x.2 x.1) then 2 else 0) -
      (if Even (r x.1 x.2) ∧ Even (r x.2 x.1) then 2 else 0) := by
    rw [sign, sign]
    simp only [Nat.odd_iff, Nat.even_iff]
    split_ifs <;> omega
  have t := (upper_triangle hp).symm.trans (transpose_triangle n f diag)
  rw [sum_congr rfl (fun x _ => pair x), sum_sub_distrib, ← sum_filter, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at t
  dsimp only [D]
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R3.H2 := by
  intro h₁ h₂ n hp
  have e := reciprocal_count hp
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [show n = 2*m by omega] at hp e ⊢
    have h := h₁ m (by rw [show 4*m+1 = 2*(2*m)+1 by omega]; exact hp)
    dsimp only at h e
    omega
  · rw [show n = 2*m+1 by omega] at hp e ⊢
    have h := h₂ m (by rw [show 4*m+3 = 2*(2*m+1)+1 by omega]; exact hp)
    dsimp only at h e
    omega

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H2_R1
