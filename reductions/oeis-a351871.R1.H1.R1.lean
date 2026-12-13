import OMAReductions.R_oeis_a351871_R1

/-!
# Logarithmic returns to coprime pairs in the odd gcd recurrence

At unequal odd inputs with a nonunit gcd, the new output is at most
seven ninths of the previous maximum. Equal odd inputs are followed
immediately by a coprime pair. Over six consecutive updates before
the next coprime pair the current maximum therefore halves. This
bounds the waiting time logarithmically and reduces the no-repeat
question to the return states whose entries are coprime.

This strengthens the previously noted linear upper bound for returns
in the project notes: the improvement is for odd orbits only.
-/
namespace OMA.R_oeis_a351871_R1_H1_R1

private def out (x y : ℕ) : ℕ := x.gcd y+(x+y)/x.gcd y

private theorem odd_div_gcd {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    Odd (x/(x.gcd y)) ∧ Odd (y/(x.gcd y)) := by
  have h1 : (x/(x.gcd y)) ∣ x := ⟨x.gcd y,Nat.div_mul_cancel (Nat.gcd_dvd_left x y) |>.symm⟩
  have h2 : (y/(x.gcd y)) ∣ y := ⟨x.gcd y,Nat.div_mul_cancel (Nat.gcd_dvd_right x y) |>.symm⟩
  exact ⟨hx.of_dvd_nat h1,hy.of_dvd_nat h2⟩

private theorem odd_out {x y : ℕ} (hx : Odd x) (hy : Odd y) : Odd (out x y) := by
  have hg := hx.of_dvd_nat (Nat.gcd_dvd_left x y)
  obtain ⟨hqx,hqy⟩ := odd_div_gcd hx hy
  unfold out
  rw [Nat.add_div_of_dvd_right (Nat.gcd_dvd_left x y)]
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hqx
  obtain ⟨c,hc⟩ := hqy
  exact ⟨a+b+c+1,by omega⟩

private theorem equal_forces_unit {x : ℕ} (hx : Odd x) : x.gcd (out x x)=1 := by
  have xp := hx.pos
  have hadd : out x x=x+2 := by
    unfold out
    rw [Nat.gcd_self, Nat.add_div_of_dvd_right dvd_rfl, Nat.div_self xp]
  rw [hadd, add_comm x 2, Nat.gcd_add_self_right]
  have hg := hx.of_dvd_nat (Nat.gcd_dvd_left x 2)
  have h2 := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) (Nat.gcd_dvd_right x 2)
  have ho := Nat.odd_iff.mp hg
  omega

/-- The optimal uniform one-output contraction for unequal odd inputs
with nonunit gcd. Equality is attained for the pair (3,9). -/
theorem contract {x y : ℕ} (hx : Odd x) (hy : Odd y)
    (hne : x≠y) (hg1 : x.gcd y≠1) :
    9*out x y ≤ 7*max x y := by
  let g := x.gcd y
  let a := x/g
  let b := y/g
  let M := max a b
  have hog : Odd g := hx.of_dvd_nat (Nat.gcd_dvd_left x y)
  have hgp : 3≤g := by
    have ho := Nat.odd_iff.mp hog
    change g ≠ 1 at hg1
    omega
  obtain ⟨hoa,hob⟩ := odd_div_gcd hx hy
  change Odd a at hoa
  change Odd b at hob
  have hxa : a*g=x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hyb : b*g=y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have hne' : a≠b := by
    intro h
    apply hne
    rw [← hxa, ← hyb, h]
  have hsum : a+b+2≤2*M ∧ 3≤M := by
    have hpa := hoa.pos
    have hpb := hob.pos
    have hra := Nat.odd_iff.mp hoa
    have hrb := Nat.odd_iff.mp hob
    dsimp [M]
    rcases le_total a b with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hmax : max x y = M*g := by
    rw [← hxa, ← hyb]
    dsimp [M]
    rcases le_total a b with h | h
    · rw [max_eq_right (Nat.mul_le_mul_right g h),max_eq_right h]
    · rw [max_eq_left (Nat.mul_le_mul_right g h),max_eq_left h]
  have hout : out x y=g+(a+b) := by
    exact congrArg (g+·) (Nat.add_div_of_dvd_right (Nat.gcd_dvd_left x y))
  rw [hout,hmax]
  have hh : (9:ℤ)*((g:ℤ)+(a:ℤ)+(b:ℤ)) ≤ 7*(M:ℤ)*(g:ℤ) := by
    have hg' : (3:ℤ)≤g := by exact_mod_cast hgp
    have hm' : (3:ℤ)≤M := by exact_mod_cast hsum.2
    have hs' : (a:ℤ)+b+2≤2*(M:ℤ) := by exact_mod_cast hsum.1
    nlinarith [mul_nonneg (show 0≤(g:ℤ)-3 by omega) (show 0≤(M:ℤ)-3 by omega)]
  exact_mod_cast (by linarith only [hh] :
    (9:ℤ)*((g:ℤ)+((a:ℤ)+b)) ≤ 7*((M:ℤ)*g))



open OMA.S_oeis_a351871

private def G (x y i : ℕ) : ℕ := (st x y i).1.gcd (st x y i).2
private def W (x y i : ℕ) : ℕ := max (st x y i).1 (st x y i).2

private theorem odd_states {x y : ℕ} (hx : Odd x) (hy : Odd y) (i : ℕ) :
    Odd (st x y i).1 ∧ Odd (st x y i).2 := by
  induction i with
  | zero => exact ⟨hx,hy⟩
  | succ i ih => exact ⟨ih.2,odd_out ih.1 ih.2⟩

private theorem out_contract_at {x y : ℕ} (hx : Odd x) (hy : Odd y) (i : ℕ)
    (h₁ : G x y i ≠ 1) (h₂ : G x y (i+1) ≠ 1) :
    9*(st x y (i+1)).2 ≤ 7*W x y i := by
  obtain ⟨ho₁,ho₂⟩ := odd_states hx hy i
  have hne : (st x y i).1 ≠ (st x y i).2 := by
    intro he
    apply h₂
    change (st x y i).2.gcd (out (st x y i).1 (st x y i).2)=1
    rw [he]
    exact equal_forces_unit ho₂
  exact contract ho₁ ho₂ hne h₁

private theorem max_weak_step {x y : ℕ} (hx : Odd x) (hy : Odd y) (i : ℕ)
    (h₁ : G x y i ≠ 1) (h₂ : G x y (i+1) ≠ 1) :
    W x y (i+1) ≤ W x y i := by
  have h := out_contract_at hx hy i h₁ h₂
  change max (st x y i).2 (st x y (i+1)).2 ≤ W x y i
  exact max_le (le_max_right _ _) (by omega)

private theorem max_contract_two {x y : ℕ} (hx : Odd x) (hy : Odd y) (i : ℕ)
    (h₁ : G x y i ≠ 1) (h₂ : G x y (i+1) ≠ 1) (h₃ : G x y (i+2) ≠ 1) :
    9*W x y (i+2) ≤ 7*W x y i := by
  have h := out_contract_at hx hy i h₁ h₂
  have h' := out_contract_at hx hy (i+1) h₂ h₃
  change 9*(st x y (i+2)).2 ≤ 7*W x y (i+1) at h'
  have hw := max_weak_step hx hy i h₁ h₂
  change 9*max (st x y (i+1)).2 (st x y (i+2)).2 ≤ 7*W x y i
  rcases le_total (st x y (i+1)).2 (st x y (i+2)).2 with he | he
  · rw [max_eq_right he]; omega
  · rwa [max_eq_left he]

private theorem max_half_six {x y : ℕ} (hx : Odd x) (hy : Odd y) (i : ℕ)
    (h : ∀ j ≤ 6, G x y (i+j) ≠ 1) :
    2*W x y (i+6) ≤ W x y i := by
  have c₀ := max_contract_two hx hy i (h 0 (by decide))
    (h 1 (by decide)) (h 2 (by decide))
  have c₂ := max_contract_two hx hy (i+2) (h 2 (by decide))
    (h 3 (by decide)) (h 4 (by decide))
  have c₄ := max_contract_two hx hy (i+4) (h 4 (by decide))
    (h 5 (by decide)) (h 6 (by decide))
  change 9*W x y (i+4) ≤ 7*W x y (i+2) at c₂
  change 9*W x y (i+6) ≤ 7*W x y (i+4) at c₄
  omega

private theorem max_half_many {x y : ℕ} (hx : Odd x) (hy : Odd y) (i e : ℕ)
    (h : ∀ j ≤ 6*e, G x y (i+j) ≠ 1) :
    2^e*W x y (i+6*e) ≤ W x y i := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h₀ := ih (fun j hj => h j (by omega))
    have h₁ : 2*W x y (i+6*(e+1)) ≤ W x y (i+6*e) := by
      have ht := max_half_six hx hy (i+6*e) (fun j hj => by
        rw [add_assoc]
        exact h _ (by omega))
      rwa [show i+6*(e+1)=i+6*e+6 by omega]
    calc
      _ = 2^e*(2*W x y (i+6*(e+1))) := by rw [pow_succ,mul_assoc]
      _ ≤ 2^e*W x y (i+6*e) := Nat.mul_le_mul_left _ h₁
      _ ≤ _ := h₀

/-- Every odd orbit reaches a coprime pair within six times the number
of bits in the current maximum. -/
theorem return_before {x y : ℕ} (hx : Odd x) (hy : Odd y) (i : ℕ) :
    ∃ j ≤ 6*(Nat.log 2 (W x y i)+1), G x y (i+j)=1 := by
  let e := Nat.log 2 (W x y i)+1
  by_contra! H
  have hc := max_half_many hx hy i e H
  have hp : 0 < W x y (i+6*e) := (odd_states hx hy _).1.pos.trans_le (le_max_left _ _)
  have hpow : 2^e ≤ 2^e*W x y (i+6*e) := Nat.le_mul_of_pos_right _ hp
  have hlt : W x y i < 2^e := Nat.lt_pow_succ_log_self (by decide) _
  exact (not_lt_of_ge (hpow.trans hc)) hlt

private theorem same_tail {x y i j : ℕ} (he : st x y i=st x y j) (t : ℕ) :
    st x y (i+t)=st x y (j+t) := by
  induction t with
  | zero => simpa using he
  | succ t ih =>
    change st x y ((i+t)+1)=st x y ((j+t)+1)
    simp only [st,ih]

/-- The quantitative return theorem, proved by geometric contraction. -/
def H1 : Prop := ∀ x y : ℕ, Odd x → Odd y → ∀ i : ℕ,
  ∃ j ≤ 6*(Nat.log 2 (W x y i)+1), G x y (i+j)=1

/-- The remaining cycle obstruction only needs to be checked on
coprime states, not on all odd pairs visited by the recurrence. -/
def H2 : Prop := ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → Odd x → Odd y →
  ∀ i j, G x y i=1 → st x y i=st x y j → i=j

theorem return_certificate : H1 := by
  intro x y hx hy i
  exact return_before hx hy i

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1.H1 := by
  intro h₁ h₂ x y hxp hyp hx hy i j he
  obtain ⟨t,_,hu⟩ := h₁ x y hx hy i
  have H := h₂ x y hxp hyp hx hy (i+t) (j+t) hu (same_tail he t)
  omega

theorem exact_coprime_reduction : H2 ↔ (OMA.R_oeis_a351871_R1.H1) := by
  constructor
  · exact main return_certificate
  · intro h x y hxp hyp hx hy i j _ he
    exact h x y hxp hyp hx hy i j he

end OMA.R_oeis_a351871_R1_H1_R1
