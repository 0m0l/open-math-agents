import OMAReductions.R_oeis_a224242_R2
import Mathlib

private theorem sameBlock {u v R r : ℕ} (p : ∃ s : ℕ, R = 2^s)
    (hu : r*R ≤ u) (hu' : u < (r+1)*R)
    (hv : r*R ≤ v) (hv' : v < (r+1)*R) : u ^^^ v < R := by
  obtain ⟨s,rfl⟩ := p
  have h : (u ^^^ v) / 2^s = 0 := by
    rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt_le hu hu',
      Nat.div_eq_of_lt_le hv hv',Nat.xor_self]
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^s)).mp
    (by omega : (u ^^^ v) / 2^s < 1) |>.trans_le (by simp)

private theorem crossBlock {u v P : ℕ} (pow : ∃ s : ℕ, P = 2^s)
    (huv : u ≤ v) (high : P ≤ u ^^^ v) :
    (u/P+1)*P ≤ v := by
  have he : u/P*P ≤ u := Nat.div_mul_le_self u P
  have ht : u < (u/P+1)*P := by
    have hp : 0 < P := by obtain ⟨s,rfl⟩ := pow; positivity
    rw [add_mul,one_mul,mul_comm (u/P)]
    have := Nat.mod_add_div u P
    have := Nat.mod_lt u hp
    omega
  by_contra! h
  exact (not_lt.mpr high) (sameBlock pow he ht (he.trans huv) h)

theorem OMA.solution : OMA.R_oeis_a224242_R2.H3 := by
  rintro B q y a ⟨s,pow⟩ hb hq ha hs hroot eq high
  by_contra! size
  have ps : B^3 = 2^(s*3) := by rw [pow,pow_mul]
  have sp : 0 < s := by
    by_contra! h
    rw [show s=0 by omega,pow_zero] at pow
    omega
  let M : ℕ := 2^(s*3-1)
  have cut : B^3 = 2*M := by
    rw [ps]
    unfold M
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  let u := (B*q)^2
  let k := B*q
  have pos : 1 ≤ k := Nat.mul_pos (by omega) (by omega)
  let t := u/B^3
  have htop : (t+1)*B^3 ≤ (k+1)^2 :=
    crossBlock ⟨s*3,ps⟩ (Nat.pow_le_pow_left (by omega : k ≤ k+1) _) high
  have he : (k-1)^2 + 2*k = k^2+1 := by
    have hk : k-1+1=k := by omega
    nlinarith only [hk,congrArg (fun z : ℕ => z^2) hk]
  have hbot : u < (t+1)*B^3 := by
    have := Nat.mod_add_div u (B^3)
    have := Nat.mod_lt u (show 0 < B^3 by positivity)
    unfold t
    rw [add_mul,one_mul,mul_comm (u/B^3)]
    omega
  change k^2 < (t+1)*B^3 at hbot
  change 8*(k+1) ≤ B^3 at size
  have bk : k^2 ^^^ (k-1)^2 < M := by
    rw [cut] at hbot htop size
    apply sameBlock (R:=M) (r:=2*t+1) ⟨s*3-1,rfl⟩ <;> unfold M at * <;> linarith only [he,hbot,htop,size,pos]
  change k^2 ^^^ (k-1)^2 = y^2 at eq
  rw [eq] at bk
  have hc : B^2*(q^2%B) = k^2 % (B^3) := by
    unfold k
    rw [mul_pow,show B^3=B^2*B by ring,Nat.mul_mod_mul_left]
  have le : k^2%(B^3) ≤ (B*a)^2 := by
    rw [← hc,← hs,mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.mod_le _ _)
  have near : 7*(B*a) ≤ 8*y := by
    have h1 : 1 ≤ a := by omega
    have h2 := Nat.mul_le_mul_left B h1
    omega
  have lt : 4*(B*a)^2 < 3*B^3 := by
    nlinarith only [Nat.pow_le_pow_left near 2,bk,cut]
  have hm : k^2 % B^3 + t*B^3 = k^2 := by
    rw [mul_comm t]
    exact Nat.mod_add_div _ _
  nlinarith only [hm,le,lt,htop,size]
