import OMAReductions.R_oeis_a394410_R1

/-! Reject the first 256 possible divisors without materializing the
enormous quotient. The remaining two classes of multipliers modulo
three give separate divisor exclusion problems. -/
namespace OMA.R_oeis_a394410_R1_H1_R1
open OMA.S_oeis_a394410

private def P : ℕ := 10432944231518126190458416657023933731548823182242327927044209
private def quotient (p : ℕ) : ℕ := (p^p+1)/(p+1)
private def candidateFor (p k : ℕ) : ℕ := 2*p*k+1
private abbrev R : ℕ := quotient P
private abbrev candidate (k : ℕ) : ℕ := candidateFor P k

private def modPower (a e m : ℕ) : ℕ → ℕ
  | 0 => 1%m
  | fuel+1 =>
    let r := modPower a (e/2) m fuel
    (r*r*(if e%2=0 then 1 else a))%m

private theorem modPower_spec (fuel a e m : ℕ) (he : e<2^fuel) :
    modPower a e m fuel=a^e%m := by
  induction fuel generalizing e with
  | zero =>
      have h : e=0 := by simp only [pow_zero] at he; omega
      simp [h,modPower]
  | succ f ih =>
      have er : e/2<2^f := by rw [pow_succ] at he; omega
      have eq : a^e = (a^(e/2))^2 * (if e%2=0 then 1 else a) := by
        calc
          a^e = a^((e/2)*2+e%2) := congrArg (fun x => a^x) (by omega)
          _ = _ := by
            rw [pow_add,pow_mul]
            rcases (show e%2=0 ∨ e%2=1 by omega) with h|h <;> simp [h]
      rw [modPower,ih (e/2) er,eq,pow_two]
      have sq := (Nat.mul_mod (a^(e/2)) (a^(e/2)) m).symm
      rw [Nat.mul_mod ((a^(e/2)%m)*(a^(e/2)%m)) (if e%2=0 then 1 else a) m,
        sq,← Nat.mul_mod]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
private theorem checked : ∀ k : Fin 256,
    modPower P P (candidate (k.val+1)) 204 ≠ candidate (k.val+1)-1 := by
  decide +kernel

private theorem residue {k : ℕ} (hk : 0<k) (hd : candidate k∣P^P+1) :
    P^P%candidate k = candidate k-1 := by
  have pos : 1<candidate k := by
    unfold candidate candidateFor
    have := Nat.le_mul_of_pos_right (2*P) hk
    have : 0<P := by decide
    omega
  have h := Nat.add_mod (P^P) 1 (candidate k)
  rw [Nat.mod_eq_zero_of_dvd hd,Nat.mod_eq_of_lt pos] at h
  have past := Nat.mod_lt (P^P) (by omega : 0<candidate k)
  by_cases early : P^P%candidate k+1<candidate k
  · rw [Nat.mod_eq_of_lt early] at h
    omega
  · omega

private theorem noSmall {k : ℕ} (hk : 0<k) (small : k≤256) :
    ¬candidate k∣P^P+1 := by
  intro h
  let i : Fin 256 := ⟨k-1,by omega⟩
  have bound : P<2^204 := by decide
  have ev := checked i
  have eq : i.val+1=k := by dsimp [i]; omega
  rw [eq,modPower_spec 204 P P (candidate k) bound] at ev
  exact ev (residue hk h)

private theorem noThirdClass {k : ℕ} (hk : 0<k) (qprime : (candidate k).Prime) :
    k%3≠1 := by
  intro h
  have c : P ≡ 1 [MOD 3] := by decide
  have v : k ≡ 1 [MOD 3] := by simpa [Nat.ModEq] using h
  have zero : candidate k ≡ 0 [MOD 3] := by
    exact (((Nat.ModEq.refl 2).mul c).mul v).add_right 1 |>.trans
      (by decide : 3 ≡ 0 [MOD 3])
  have hq : 3<candidate k := by
    unfold candidate candidateFor
    have := Nat.le_mul_of_pos_right (2*P) hk
    have : 1<P := by decide
    omega
  rcases (Nat.dvd_prime qprime).mp (Nat.modEq_zero_iff_dvd.mp zero) with h|h <;> omega

private def CandidateFree (p : ℕ) : Prop := ∀ k : ℕ, 0<k → (candidateFor p k).Prime →
  (candidateFor p k)^2≤quotient p → ¬candidateFor p k∣p^p+1

private theorem primeFromCandidates {p : ℕ} (pp : p.Prime) (po : Odd p)
    (exclude : CandidateFree p) : ((p^p+1)/(p+1)).Prime := by
  let v := quotient p
  have p₂ := pp.two_le
  have p₃ : 3≤p := by
    have odd := Nat.odd_iff.mp po
    omega
  have large : 2≤v := by
    change 2≤(p^p+1)/(p+1)
    apply (Nat.le_div_iff_mul_le (by omega : 0<p+1)).mpr
    have h := Nat.pow_le_pow_right pp.pos p₂
    have lower : 2*(p+1)≤p^2+1 := by
      have m := Nat.mul_le_mul_left p p₃
      nlinarith only [m,p₂]
    exact lower.trans (Nat.add_le_add_right h 1)
  change v.Prime
  by_contra composite
  let q := v.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega : v≠1)
  have div : q∣v := Nat.minFac_dvd v
  have size : q^2≤v := Nat.minFac_sq_le_self (by omega) composite
  obtain ⟨k,hk⟩ := OMA.R_oeis_a394410_R1.prime_factor_progression pp po qp div
  have qeq : q=candidateFor p k := by
    unfold candidateFor
    have := qp.two_le
    omega
  have positive : 0<k := by
    have qmin := qp.two_le
    by_contra! h
    have e : k=0 := by omega
    simp [candidateFor,e] at qeq
    omega
  have divFull : q∣p^p+1 := by
    have d : p+1∣p^p+1 := by simpa only [one_pow] using po.nat_add_dvd_pow_add_pow (x:=p) (y:=1)
    exact div.trans (show v∣p^p+1 from ⟨p+1,(Nat.div_mul_cancel d).symm⟩)
  rw [qeq] at qp size divFull
  exact exclude k positive qp size divFull

private theorem finish (p : ℕ) (eq : p=a 10) (pp : p.Prime) (po : Odd p)
    (free : CandidateFree p) : OMA.R_oeis_a394410_R1.H1 :=
  Eq.ndrec (motive:=fun t : ℕ => Nat.Prime ((t^t+1)/(t+1)))
    (primeFromCandidates pp po free) eq

def H1 : Prop := ∀ k : ℕ, 256<k → k%3=0 → (candidate k).Prime →
  (candidate k)^2≤R → ¬candidate k∣P^P+1

def H2 : Prop := ∀ k : ℕ, 256<k → k%3=2 → (candidate k).Prime →
  (candidate k)^2≤R → ¬candidate k∣P^P+1

theorem main : H1 → H2 → OMA.R_oeis_a394410_R1.H1 := by
  intro first second
  apply finish P rfl OMA.R_oeis_a394410_R1.tenth_term_prime (by decide)
  intro k positive qp size divFull
  have big : 256<k := by
    by_contra! small
    exact noSmall positive small divFull
  have h3 := noThirdClass positive qp
  rcases (show k%3=0 ∨ k%3=2 by omega) with h|h
  · exact first k big h qp size divFull
  · exact second k big h qp size divFull

end OMA.R_oeis_a394410_R1_H1_R1
