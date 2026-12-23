import OMAReductions.R_oeis_a224241_R2
import Mathlib

private theorem signedRoot (B x r z : ℤ) (hs : ∃ s : ℕ, B = 2^s)
    (hb : 4 ≤ B) (eq : x^2 = 1 + 2*B*r + B^2*z) :
    r%2=1 → z%2=0 → ∃ a l : ℤ, x^2 = (1+B*a)^2 ∧ a%2=1 ∧ 2*(r-a)=B*(2*l+1) := by
  intro hr hz
  obtain ⟨s,h⟩ := hs
  have hs2 : 2 ≤ s := by
    by_contra! hle
    interval_cases s <;> norm_num at h <;> omega
  obtain ⟨D,hD⟩ : ∃ D : ℤ, B = 4*D := by
    refine ⟨2^(s-2),?_⟩
    rw [h,show (4:ℤ)=2^2 by norm_num,← pow_add,show 2+(s-2)=s by omega]
  have ho : x%2 = 1 := by
    by_contra hn
    obtain ⟨a,ha⟩ : ∃ a : ℤ, x = 2*a := ⟨x/2,by omega⟩
    rw [ha,hD] at eq
    ring_nf at eq
    omega
  obtain ⟨w,t,hw,ht⟩ : ∃ w t : ℤ, (x=w ∨ -x=w) ∧ w=4*t+1 := by
    by_cases h4 : x%4 = 1
    · exact ⟨x,x/4,Or.inl rfl,by omega⟩
    · exact ⟨-x,(-x)/4,Or.inr rfl,by omega⟩
  have he : w^2 = 1 + 2*B*r + B^2*z := by rcases hw with e|e <;> rw [← e] <;> nlinarith
  have cp : IsCoprime B (2*t+1) := by
    rw [h]
    exact (show IsCoprime (2:ℤ) (2*t+1) from ⟨-t,1,by ring⟩).pow_left
  have div : B ∣ (w-1)*(2*t+1) := by
    refine ⟨r+2*D*z,?_⟩
    rw [ht,hD] at he ⊢
    linarith
  obtain ⟨a,ha⟩ := cp.dvd_of_dvd_mul_right div
  have wa : w = B*a+1 := by omega
  have ea : 2*a = 2*r + B*(z-a^2) := by
    apply mul_left_cancel₀ (by omega : B ≠ 0)
    rw [wa] at he
    linarith
  have ea' : a = r+2*D*(z-a^2) := by rw [hD] at ea; linarith
  have ha2 : a%2 = 1 := by
    rw [show 2*D*(z-a^2)=2*(D*(z-a^2)) by ring] at ea'
    omega
  have ha3 : a^2%2 = 1 := by rw [pow_two,Int.mul_emod,ha2]; decide
  obtain ⟨l,hl⟩ : ∃ l : ℤ, a^2-z=2*l+1 := ⟨(a^2-z)/2,by omega⟩
  refine ⟨a,l,?_,ha2,?_⟩
  · rw [add_comm,← wa]
    linarith
  · rw [← hl]
    linarith

private theorem flipBit (R u v : ℕ) (ps : ∃ s : ℕ, R=2^s) :
    ∃ z : ℤ, ((R*u ^^^ (R*u+v) : ℕ) : ℤ) = v + 2*(R:ℤ)*z := by
  obtain ⟨s,rfl⟩ := ps
  have hp : 0 < 2^s := by positivity
  let W := (2^s*u ^^^ (2^s*u+v))
  have hm : W % 2^s = v % 2^s := by
    unfold W
    rw [Nat.xor_mod_two_pow,Nat.mul_mod_right,Nat.zero_xor,Nat.mul_add_mod]
  have hdiv : W / 2^s % 2 = v / 2^s % 2 := by
    unfold W
    rw [Nat.xor_div_two_pow,Nat.xor_mod_two_eq,Nat.mul_div_cancel_left _ hp,
        Nat.mul_add_div hp]
    omega
  obtain ⟨z,hz⟩ : ∃ z : ℤ, ((W / 2^s : ℕ):ℤ) = (v / 2^s : ℕ) + 2*z :=
    ⟨(((W / 2^s : ℕ):ℤ) - (v / 2^s : ℕ))/2,by omega⟩
  refine ⟨z,?_⟩
  have hi := Nat.mod_add_div W (2^s)
  have hj := Nat.mod_add_div v (2^s)
  rw [hm] at hi
  change (W:ℤ) = _
  have he : (W:ℤ) - v = (2^s:ℕ)*(((W / 2^s : ℕ):ℤ) - (v / 2^s : ℕ)) := by
    rw [mul_sub]
    push_cast
    have hu := congrArg (fun n : ℕ => (n:ℤ)) hi
    have hv := congrArg (fun n : ℕ => (n:ℤ)) hj
    push_cast at hu hv
    linarith
  rw [hz] at he
  push_cast at he ⊢
  linarith

theorem OMA.solution : OMA.R_oeis_a224241_R2.H2 := by
  rintro B q x y ⟨s,h⟩ hb hq hx hy
  have hp : B^2=2^(s*2) := by rw [h,pow_mul]
  have sp : 6 ≤ s := by
    by_contra! hle
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show s ≤ 5 by omega)
    omega
  let C : ℤ := 2^(s-1)
  have hc : (B:ℤ)=2*C := by
    rw [h,Nat.cast_pow,Nat.cast_ofNat]
    unfold C
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hd : 16 ∣ (B:ℤ) := by
    rw [h,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_dvd_pow 2 (show 4 ≤ s by omega)
  obtain ⟨u,hu⟩ := flipBit (B^2) (q^2) (2*B*q+1) ⟨_,hp⟩
  obtain ⟨v,hv⟩ := flipBit (B^2) (q^2) (4*B*q+4) ⟨_,hp⟩
  rw [← mul_pow,show (B*q)^2+(2*B*q+1)=(B*q+1)^2 by ring,hx] at hu
  rw [← mul_pow,show (B*q)^2+(4*B*q+4)=(B*q+2)^2 by ring,hy] at hv
  push_cast at hu hv
  obtain ⟨a,l,ea,ha,la⟩ := signedRoot B x q (2*u) ⟨s,by exact_mod_cast h⟩
    (by omega) (by linarith only [hu]) (by omega) (by omega)
  obtain ⟨Y,hY⟩ : ∃ Y : ℤ, (y:ℤ)=2*Y := by
    by_cases hye : (y:ℤ)%2=0
    · exact ⟨y/2,by omega⟩
    obtain ⟨k,hk⟩ : ∃ k : ℤ, (y:ℤ)=2*k+1 := ⟨y/2,by omega⟩
    rw [hk] at hv
    ring_nf at hv
    omega
  have ev : Y^2=1+2*C*q+C^2*(2*v) := by
    rw [hY,hc] at hv
    linarith only [hv]
  obtain ⟨b,j,eb,hb',lb⟩ := signedRoot C Y q (2*v) ⟨s-1,rfl⟩
    (by omega) ev (by omega) (by omega)
  refine ⟨a,b,ea,?_,⟨2*l-j,?_⟩,?_⟩
  · rw [hY,hc]
    linarith only [eb]
  · rw [hc] at la ⊢
    linarith only [la,lb]
  · obtain ⟨m,hm⟩ := hd
    have hdiff : 4*(b-a)=(B:ℤ)*(2*(2*l-j)+1) := by
      rw [hc] at la ⊢
      linarith only [la,lb]
    rw [hm,mul_assoc] at hdiff
    exact ⟨(a+b)/4,by omega⟩
