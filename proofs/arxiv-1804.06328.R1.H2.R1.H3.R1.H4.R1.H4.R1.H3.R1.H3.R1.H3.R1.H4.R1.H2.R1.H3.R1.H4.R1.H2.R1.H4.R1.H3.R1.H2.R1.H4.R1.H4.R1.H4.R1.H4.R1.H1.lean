import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# The smaller prime valuation forces a missing unit difference

Cancel common prime factors in the size divisibilities. The remaining
factor of p makes any positive unit multiplicity too large.
-/

namespace SplitCube

private lemma cancel {a b x : ℕ} (ap : 0<a) (_bp : 0<b)
    (free : ∀ l : ℕ, l.Prime → ¬l^3∣a*b) (d : a∣b^2*x) : a∣b*x := by
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ ap
  have ua : g*u=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have vb : g*v=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have uv : u.Coprime v := Nat.coprime_div_gcd_div_gcd gp
  have ug : u.Coprime g := by
    apply Nat.coprime_of_dvd
    intro l hl lu lg
    apply free l hl
    rw [← ua,← vb,pow_succ,pow_two]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul lg lu) (dvd_mul_of_dvd_left lg _)
  have ux : u∣x := by
    apply (ug.mul_right (uv.pow_right 2)).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [ua,← mul_assoc,← mul_assoc,← pow_two,← mul_pow,vb]
    exact d
  rw [← ua,← vb,mul_assoc]
  exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right ux _)

private lemma orient {p m a b x : ℕ} (hp : p.Prime) (np : ¬p∣m)
    (free : ∀ l : ℕ, l.Prime → ¬l^3∣m)
    (ap : 0<a) (bp : 0<b) (e : a*b=m)
    (ds : p*a∣(p^2*b)^2*x) (bound : x*(p^2*b)<2*(p*a)) : x=0 := by
  have pa : ¬p∣a := fun h => np (e ▸ dvd_mul_of_dvd_left h b)
  have d : a∣b^2*x := by
    apply ((hp.coprime_iff_not_dvd.mpr pa).symm.pow_right 4).dvd_of_dvd_mul_left
    rw [← mul_assoc,show p^4=(p^2)^2 by ring,← mul_pow]
    exact (dvd_mul_left _ _).trans ds
  have c := cancel ap bp (by rw [e];exact free) d
  by_contra h
  have u := Nat.le_of_dvd (Nat.mul_pos bp (Nat.pos_of_ne_zero h)) c
  have w := Nat.mul_le_mul hp.two_le u
  apply bound.not_ge
  calc
    _ = p*(2*a) := by ring
    _ ≤ p*(p*(b*x)) := Nat.mul_le_mul_left p w
    _ = _ := by ring

theorem solve : ∀ p m s t x y : ℕ, p.Prime → ¬p∣m → (∀ l : ℕ, l.Prime → ¬ l^3∣m) →
    0<s → 0<t → s*t=p^3*m →
    (∃ l : ℕ, l.Prime ∧ l∣s ∧ l∣t ∧ l^3∣s*t) →
    s∣t^2*x → t∣s^2*y → x*t<2*s → y*s<2*t →
    ∃ a b : ℕ, a*b=m ∧ ¬p∣a ∧ ¬p∣b ∧
      ((s=p*a ∧ t=p^2*b ∧ x=0) ∨ (t=p*a ∧ s=p^2*b ∧ y=0)) := by
  intro p m s t x y hp np free sp tp eq shared ds dt xs yt
  obtain ⟨l,hl,ls,lt,l3⟩ := shared
  have le : l=p := by
    by_contra h
    rw [eq] at l3
    exact free l hl ((((Nat.coprime_primes hl hp).mpr h).pow_left 3 |>.pow_right 3).dvd_of_dvd_mul_left l3)
  subst l
  obtain ⟨i,rfl⟩ := ls
  obtain ⟨j,rfl⟩ := lt
  have c : i*j=p*m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    calc
      _ = p*i*(p*j) := by ring
      _ = _ := eq.trans (by ring)
  have go {a b z : ℕ} (sa : 0<p*a) (tb : 0<p^2*b) (ab : a*b=m)
      (div : p*a∣(p^2*b)^2*z) (bd : z*(p^2*b)<2*(p*a)) :
      ¬p∣a ∧ ¬p∣b ∧ z=0 := by
    rw [← ab] at np
    exact ⟨fun d => np (dvd_mul_of_dvd_left d _),fun d => np (dvd_mul_of_dvd_right d _),
      orient hp (by rwa [← ab]) free (Nat.pos_of_mul_pos_left sa) (Nat.pos_of_mul_pos_left tb) ab div bd⟩
  rcases hp.dvd_mul.mp (show p∣i*j from ⟨m,c⟩) with ⟨b,hb⟩|⟨b,hb⟩
  · have f : p*i=p^2*b := by rw [hb];ring
    have e : j*b=m := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← c,hb];ring
    rw [f] at sp dt yt ⊢
    obtain ⟨a,d,z⟩ := go tp sp e dt yt
    exact ⟨j,b,e,a,d,Or.inr ⟨rfl,rfl,z⟩⟩
  · have f : p*j=p^2*b := by rw [hb];ring
    have e : i*b=m := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← c,hb];ring
    rw [f] at tp ds xs ⊢
    obtain ⟨a,d,z⟩ := go sp tp e ds xs
    exact ⟨i,b,e,a,d,Or.inl ⟨rfl,rfl,z⟩⟩

end SplitCube

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := SplitCube.solve
