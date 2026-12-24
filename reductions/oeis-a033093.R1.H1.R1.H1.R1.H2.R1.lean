import OMAReductions.R_oeis_a033093_R1_H1_R1_H1_R1

-- Reduction oeis-a033093.R1.H1.R1.H1.R1.H2.R1 of step oeis-a033093.R1.H1.R1.H1.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a033093_R1_H1_R1_H1_R1_H2_R1

open Finset

/-- Squaring reduces the period calculation to LTE at 4. -/
lemma lift_gap {m k l : ℕ} (kl : k < l)
    (same : 2^k - 1 ≡ 2^l - 1 [MOD 3^(m+1)]) : 3^m ≤ l-k := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h : 2^k ≡ 2^l [MOD 3^(m+1)] := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ 2^k by exact Nat.pow_pos (by decide)),
      Nat.sub_add_cancel (show 1 ≤ 2^l by exact Nat.pow_pos (by decide))] using same.add_right 1
  have h4 : 4^k ≡ 4^l [MOD 3^(m+1)] := by
    rw [show (4:ℕ) = 2^2 by decide,pow_right_comm,pow_right_comm 2 2 l]
    exact h.pow 2
  have pos : 1 < 4^(l-k) := one_lt_pow₀ (by norm_num) (by omega)
  have dvd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide : 0<4) kl.le)).mp h4
  have fac : 4^l - 4^k = 4^k * (4^(l-k)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le kl.le]
  rw [fac] at dvd
  have d := ((show Nat.Coprime 3 4 by decide).pow (m+1) k).dvd_of_dvd_mul_left dvd
  have v := (padicValNat_dvd_iff_le (by omega : 4^(l-k)-1 ≠ 0)).mp d
  have vt := padicValNat.pow_sub_pow (x:=4) (y:=1) (p:=3) (by decide)
      (by decide) (by decide) (by decide) (n:=l-k) (by omega)
  rw [one_pow,show 4-1=3 by decide,padicValNat.self (by decide : 1<3)] at vt
  rw [vt] at v
  exact Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (by omega : l-k≠0)).mpr (by omega))

lemma low_eq {x y m : ℕ}
    (h : ∀ i < m, x/3^i%3 = y/3^i%3) : x ≡ y [MOD 3^m] := by
  induction m generalizing x y with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ m ih =>
    have a := h 0 (by omega)
    simp only [pow_zero,Nat.div_one] at a
    have b : (x/3) % 3^m = (y/3) % 3^m := ih (x:=x/3) (y:=y/3) (by
      intro i hi
      simpa only [Nat.div_div_eq_div_mul,pow_succ'] using h (i+1) (by omega))
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self] at b
    rw [← Nat.mod_mul_right_mod x 3 (3^m),← Nat.mod_mul_right_mod y 3 (3^m)] at a
    rw [pow_succ']
    unfold Nat.ModEq
    omega

lemma word_bound (m t : ℕ) (S : Finset ℕ) (hi : ∀ k ∈ S, k < 3^m)
    (few : ∀ k ∈ S,
      2^(m+1) ≤ 2^t * ∏ i : Fin (m+1), if (2^k-1)/3^i.val%3 = 0 then 1 else 2) :
    S.card * 2^(m+1) ≤ 2^t * 5^(m+1) := by
  let w := fun k : ℕ => fun i : Fin (m+1) =>
    (⟨(2^k-1)/3^i.val%3,Nat.mod_lt _ (by decide)⟩ : Fin 3)
  let f := fun j : Fin 3 => if j.val = 0 then (1:ℕ) else 2
  have inj : Set.InjOn w S := by
    intro k hk l hl eq
    have same : 2^k - 1 ≡ 2^l - 1 [MOD 3^(m+1)] := low_eq (fun i h =>
      congrArg Fin.val (congrFun eq ⟨i,h⟩))
    have := hi k hk
    have := hi l hl
    rcases lt_trichotomy k l with h|h|h
    · have := lift_gap h same;omega
    · exact h
    · have := lift_gap h same.symm;omega
  have total : (∑ u : Fin (m+1) → Fin 3, ∏ i, f (u i)) = 5^(m+1) := by
    have c : (∑ j, f j) = 5 := by decide +kernel
    have h := Fintype.prod_sum (ι:=Fin (m+1)) (κ:=fun _ => Fin 3) (fun _ j => f j)
    rw [← h];simp [c]
  let g := fun u : Fin (m+1) → Fin 3 => ∏ i, f (u i)
  calc
    S.card * 2^(m+1) = ∑ _k ∈ S, 2^(m+1) := by simp
    _ ≤ ∑ k ∈ S, 2^t * g (w k) := sum_le_sum few
    _ = 2^t * ∑ u ∈ S.image w, g u := by rw [sum_image inj,mul_sum]
    _ ≤ 2^t * ∑ u, g u := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
    _ = _ := by rw [show (∑ u, g u) = _ from total]

lemma digit_weight (m n : ℕ) (h : 3^m ≤ n) :
    2^m = 2^((((Nat.digits 3 n).take m).filter (· = 0)).length) *
    ∏ i : Fin m, if n/3^i.val%3=0 then 1 else 2 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ] at h
    have pos : 0 < 3^m := by positivity
    have a := ih (n/3) (by omega)
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega),List.take_succ_cons,
      Fin.prod_univ_succ]
    have d : (∏ i : Fin m, if n/3^(Fin.succ i).val%3=0 then (1:ℕ) else 2) =
        ∏ i : Fin m, if n/3/3^i.val%3=0 then (1:ℕ) else 2 := by
      simp only [Fin.val_succ,pow_succ',Nat.div_div_eq_div_mul]
    rw [d,pow_succ,a]
    by_cases b : n%3=0
    · simp [b,pow_succ];ring
    · simp [b];ring

lemma many_digits {m k : ℕ} (hm : 3 ≤ m) (hk : 3^m ≤ k) :
    3^(m+2) ≤ 2^k-1 := by
  have a : 2*(m+2) < 3^m := by
    clear hk
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ];omega
  have b : 3^(m+2) ≤ (2^2)^(m+2) := Nat.pow_le_pow_left (by decide) _
  rw [← pow_mul] at b
  have c := Nat.pow_lt_pow_right (by decide : 1<2) (a.trans_le hk)
  omega

lemma prefix_bound (m t : ℕ) (hm : 3 ≤ m) :
    ((Ico (3^m) (3^(m+1))).filter fun k =>
        (((Nat.digits 3 (2^k-1)).take (m+2)).filter (· = 0)).length < t).card ≤
      2^t * 5^(m+2) / 2^(m+2) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply word_bound (m+1) t
  · intro k h;exact (mem_Ico.mp (mem_filter.mp h).1).2
  intro k h
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  apply le_trans (digit_weight _ _ (many_digits hm (mem_Ico.mp h1).1)).le
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_of_lt h2))

lemma divisors_lower (k : ℕ) :
    ((Icc 2 k).filter fun d => d ∣ k).card ≤
      ((Icc 2 (2^k-1)).filter fun b => b ∣ 2^k-1 ∨ b^2 ∣ 2^k-1-1).card := by
  apply card_le_card_of_injOn (fun d => 2^d-1)
  · intro d hd
    obtain ⟨h,div⟩ := mem_filter.mp hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp h
    have := Nat.pow_le_pow_right (by decide : 0<2) lo
    have := Nat.pow_le_pow_right (by decide : 0<2) hi
    exact mem_filter.mpr ⟨mem_Icc.mpr (by dsimp;constructor <;> omega),
      Or.inl (Nat.pow_sub_one_dvd_pow_sub_one 2 div)⟩
  · intro i _ j _ e
    have a : 0 < 2^i := by positivity
    have b : 0 < 2^j := by positivity
    change 2^i-1 = 2^j-1 at e
    exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective (by omega)
/-- Prime exponents in the bounded list of sparse low ternary words. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    let S := (Ico (3^m) (3^(m+1))).filter fun k =>
      (((Nat.digits 3 (2^k-1)).take (m+2)).filter (· = 0)).length < t
    ∀ k ∈ (S.sort (· ≤ ·)).take (2^t * 5^(m+2) / 2^(m+2)),
      Nat.Prime k →
      let n := 2^k-1
      ((Icc 2 n).filter fun b => b ∣ n ∨ b^2 ∣ n-1).card < t →
      t - (((Nat.digits 3 n).take (m+2)).filter (· = 0)).length ≤
        (((Nat.digits 3 n).drop (m+2)).filter (· = 0)).length +
        ∑ b ∈ (Icc 2 (n+1)).erase 3, ((Nat.digits b n).filter (· = 0)).length

/-- Composite exponents in the same list with fewer than t divisors greater than one. -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    let S := (Ico (3^m) (3^(m+1))).filter fun k =>
      (((Nat.digits 3 (2^k-1)).take (m+2)).filter (· = 0)).length < t
    ∀ k ∈ (S.sort (· ≤ ·)).take (2^t * 5^(m+2) / 2^(m+2)),
      ¬ Nat.Prime k → ((Icc 2 k).filter fun d => d ∣ k).card < t →
      let n := 2^k-1
      ((Icc 2 n).filter fun b => b ∣ n ∨ b^2 ∣ n-1).card < t →
      t - (((Nat.digits 3 n).take (m+2)).filter (· = 0)).length ≤
        (((Nat.digits 3 n).drop (m+2)).filter (· = 0)).length +
        ∑ b ∈ (Icc 2 (n+1)).erase 3, ((Nat.digits b n).filter (· = 0)).length

theorem main : H1 → H2 → OMA.R_oeis_a033093_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a033093_R1_H1_R1_H1_R1.H2 OMA.S_oeis_a033093.a
  intro hp hc t
  obtain ⟨P,p⟩ := hp t
  obtain ⟨C,c⟩ := hc t
  refine ⟨3^(max 3 (max P C)),?_⟩
  intro k hk n div
  let m := Nat.log 3 k
  have kn : k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hk)
  have hm : max 3 (max P C) ≤ m :=
    (Nat.le_log_iff_pow_le (by decide : 1<3) kn).mpr hk
  have hk' : k ∈ Ico (3^m) (3^(m+1)) :=
    mem_Ico.mpr ⟨Nat.pow_log_le_self _ kn,Nat.lt_pow_succ_log_self (by decide) k⟩
  let z := fun b => ((Nat.digits b n).filter (· = 0)).length
  have h3 := many_digits (by omega : 3≤ m) (mem_Ico.mp hk').1
  have h4 := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1≤ m+2 by omega)
  have mem : 3 ∈ Icc 2 (n+1) := mem_Icc.mpr (by dsimp [n];omega)
  change t ≤ ∑ b ∈ Icc 2 (n+1), z b
  rw [← sum_erase_add _ _ mem]
  have split : z 3 = (((Nat.digits 3 n).take (m+2)).filter (· = 0)).length +
        (((Nat.digits 3 n).drop (m+2)).filter (· = 0)).length := by
    rw [← List.length_append,← List.filter_append,List.take_append_drop]
  by_cases few : (((Nat.digits 3 n).take (m+2)).filter (· = 0)).length < t
  · let S := (Ico (3^m) (3^(m+1))).filter fun j =>
      (((Nat.digits 3 (2^j-1)).take (m+2)).filter (· = 0)).length < t
    have bound : (S.sort (· ≤ ·)).length ≤ 2^t * 5^(m+2) / 2^(m+2) := by
      rw [length_sort]; exact prefix_bound m t (by omega)
    have h : k ∈ (S.sort (· ≤ ·)).take (2^t * 5^(m+2) / 2^(m+2)) := by
      rw [List.take_of_length_le bound,mem_sort]
      exact mem_filter.mpr ⟨hk',few⟩
    have rest : t - (((Nat.digits 3 n).take (m+2)).filter (· = 0)).length ≤
        (((Nat.digits 3 n).drop (m+2)).filter (· = 0)).length +
        ∑ b ∈ (Icc 2 (n+1)).erase 3, z b := by
      by_cases pk : Nat.Prime k
      · exact p m (by omega) k h pk div
      · exact c m (by omega) k h pk (lt_of_le_of_lt (divisors_lower k) div) div
    omega
  · omega

end OMA.R_oeis_a033093_R1_H1_R1_H1_R1_H2_R1
