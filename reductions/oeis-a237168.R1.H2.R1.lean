import OMAReductions.R_oeis_a237168_R1

-- Reduction oeis-a237168.R1.H2.R1 of step oeis-a237168.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a237168_R1_H2_R1

open Finset
open OMA.S_oeis_a237168

lemma count_pos {n p q : ℕ} (h : P n p q) : 0 < a n := by
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply (Set.finite_Iic (n,2*n)).subset
    rintro ⟨i,j⟩ ⟨e,_⟩
    change i ≤ n ∧ j ≤ 2*n
    omega
  exact (Set.ncard_pos hf).mpr ⟨(p,q),h⟩

lemma affine {n c f r : ℕ} (hc : c ∈ [2,6,12,18]) (hf : c.totient = f)
    (hr : 5 ≤ r) (hp : r.Prime) (hl : (c*r-1).Prime) (hq : (2*n+1-2*c*r).Prime)
    (hm : (f*(r-1)-1).Prime) (hu : (f*(r-1)+1).Prime) : 0 < a n := by
  have cop : r.Coprime c := by
    have h2 : r.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
      intro h;have := Nat.le_of_dvd (by decide : 0<2) h;omega)
    have h3 : r.Coprime 3 := hp.coprime_iff_not_dvd.mpr (by
      intro h;have := Nat.le_of_dvd (by decide : 0<3) h;omega)
    simp at hc
    rcases hc with rfl|rfl|rfl|rfl
    · exact h2
    · exact h2.mul_right h3
    · exact h2.mul_right (h2.mul_right h3)
    · exact h2.mul_right (h3.mul_right h3)
  have hc0 : 0 < c := by simp at hc;omega
  have hn := hq.pos
  rw [mul_assoc] at hn
  have hcr : 0 < c*r := by positivity
  apply count_pos (p:=c*r-1) (q:=2*n+1-2*c*r)
  unfold P
  rw [Nat.sub_add_cancel hcr,Nat.totient_mul cop.symm,hf,Nat.totient_prime hp]
  exact ⟨by rw [mul_assoc];omega,hl,hq,hm,hu⟩

set_option maxHeartbeats 2000000 in
lemma exceptions (n : ℕ) (h : n ∈ [3110,3375,3985,4045,4500,5160,5964,6610,10425]) : 0 < a n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply count_pos (p:=11) (q:=6197); unfold P; rw [show Nat.totient (11+1) = 4 by decide +kernel];norm_num
  · apply count_pos (p:=251) (q:=6247); unfold P; rw [show Nat.totient (251+1) = 72 by decide +kernel];norm_num
  · apply count_pos (p:=181) (q:=7607); unfold P; rw [show Nat.totient (181+1) = 72 by decide +kernel];norm_num
  · apply count_pos (p:=181) (q:=7727); unfold P; rw [show Nat.totient (181+1) = 72 by decide +kernel];norm_num
  · apply count_pos (p:=53) (q:=8893); unfold P; rw [show Nat.totient (53+1) = 18 by decide +kernel];norm_num
  · apply count_pos (p:=251) (q:=9817); unfold P; rw [show Nat.totient (251+1) = 72 by decide +kernel];norm_num
  · apply count_pos (p:=53) (q:=11821); unfold P; rw [show Nat.totient (53+1) = 18 by decide +kernel];norm_num
  · apply count_pos (p:=151) (q:=12917); unfold P; rw [show Nat.totient (151+1) = 72 by decide +kernel];norm_num
  · apply count_pos (p:=53) (q:=20743); unfold P; rw [show Nat.totient (53+1) = 18 by decide +kernel];norm_num

/- Two residues avoiding the four increasing forms and giving distinct residues
of the decreasing form. The finite check only concerns the small primes. -/
set_option maxHeartbeats 1200000 in
lemma two_options (c f l : ℕ)
    (h : (c=2 ∧ f=1) ∨ (c=6 ∧ f=2) ∨ (c=12 ∧ f=4) ∨ (c=18 ∧ f=6))
    (hl : l.Prime) (hb : 5 ≤ l) (hx : c=6 → l≠5) :
    let ok := fun r : ℕ => 3 ≤ r ∧ r ≤ 8 ∧ ¬l ∣ r ∧ ¬l ∣ c*r-1 ∧
      ¬l ∣ f*(r-1)-1 ∧ ¬l ∣ f*(r-1)+1
    ∃ r s, ok r ∧ ok s ∧ (2*c*r)%l ≠ (2*c*s)%l := by
  intro ok
  by_cases lt : l < 72
  · have cert : ∀ w : Fin 72, w.val.Prime → 5 ≤ w.val → (c=6 → w.val≠5) →
        ∃ r s : Fin 9,
          (3 ≤ r.val ∧ ¬w.val ∣ r.val ∧ ¬w.val ∣ c*r.val-1 ∧
            ¬w.val ∣ f*(r.val-1)-1 ∧ ¬w.val ∣ f*(r.val-1)+1) ∧
          (3 ≤ s.val ∧ ¬w.val ∣ s.val ∧ ¬w.val ∣ c*s.val-1 ∧
            ¬w.val ∣ f*(s.val-1)-1 ∧ ¬w.val ∣ f*(s.val-1)+1) ∧
          (2*c*r.val)%w.val ≠ (2*c*s.val)%w.val := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    obtain ⟨r,s,⟨hr,hr'⟩,⟨hs,hs'⟩,hne⟩ := cert ⟨l,lt⟩ hl hb hx
    exact ⟨r,s,⟨hr,by omega,hr'⟩,⟨hs,by omega,hs'⟩,hne⟩
  · have no (x : ℕ) (hx : 0 < x) (hu : x < 72) : ¬l ∣ x :=
      fun d => by have := Nat.le_of_dvd hx d;omega
    have good (r : ℕ) (hr : r=3 ∨ r=4) : ok r := by
      refine ⟨by omega,by omega,no _ (by omega) (by omega),no _ ?_ ?_,no _ ?_ ?_,no _ ?_ ?_⟩ <;>
        rcases hr with rfl|rfl <;> omega
    refine ⟨3,4,good 3 (.inl rfl),good 4 (.inr rfl),?_⟩
    intro e
    have m : 2*c*3 ≡ 2*c*4 [MOD l] := e
    have d := (Nat.modEq_iff_dvd' (by omega : 2*c*3 ≤ 2*c*4)).mp m
    exact no _ (by omega) (by omega) d


lemma admissible (n c f : ℕ)
    (h : (c=2 ∧ f=1 ∧ n%3 ≠ 0) ∨ (c=6 ∧ f=2 ∧ n%3=0 ∧ n%5≠4) ∨
      (c=12 ∧ f=4 ∧ n%3=0) ∨ (c=18 ∧ f=6 ∧ n%3=0)) :
    ∀ l : ℕ, l.Prime → ∃ r : ℕ, 3 ≤ r ∧ r ≤ 8 ∧ ¬l ∣ r ∧ ¬l ∣ c*r-1 ∧
      ¬l ∣ f*(r-1)-1 ∧ ¬l ∣ f*(r-1)+1 ∧ (2*c*r)%l ≠ (2*n+1)%l := by
  intro l hl
  by_cases h2 : l=2
  · subst l
    exact ⟨3,by omega⟩
  by_cases h3 : l=3
  · subst l
    exact ⟨4,by omega⟩
  by_cases hx : c=6 ∧ l=5
  · obtain ⟨rfl,rfl⟩ := hx
    exact ⟨7,by omega⟩
  have h5 : 5 ≤ l := by
    have h4 : l ≠ 4 := by rintro rfl;norm_num at hl
    have := hl.two_le
    omega
  obtain ⟨r,s,⟨hr,hr',a,b,d,e⟩,⟨hs,hs',i,j,k,m⟩,ne⟩ :=
    two_options c f l (by omega) hl h5 (by omega)
  by_cases eq : (2*c*r)%l = (2*n+1)%l
  · exact ⟨s,hs,hs',i,j,k,m,by rw [←eq];exact Ne.symm ne⟩
  exact ⟨r,hr,hr',a,b,d,e,eq⟩

open OMA.S_oeis_a237168

/-- Outside the multiples of three use p=2r−1, hence only four distinct
affine primes are needed. The local admissibility premise is proved below. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n % 3 ≠ 0 → n ∉ [3110,3985,4045,6610] →
    (∀ l : ℕ, l.Prime → ∃ r : ℕ, 3 ≤ r ∧ r ≤ 8 ∧ ¬l ∣ r ∧ ¬l ∣ 2*r-1 ∧
      ¬l ∣ r-2 ∧ (4*r)%l ≠ (2*n+1)%l) →
    ∃ r : ℕ, 5 ≤ r ∧ r.Prime ∧ (2*r-1).Prime ∧ (r-2).Prime ∧ (2*n+1-4*r).Prime

/-- When n is a multiple of three the preceding q would be divisible by
three. Instead use three systems of five affine forms. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → n % 3 = 0 → n ∉ [3375,4500,5160,5964,10425] →
    (∀ c f : ℕ, ((c=6 ∧ f=2 ∧ n%5≠4) ∨ (c=12 ∧ f=4) ∨ (c=18 ∧ f=6)) →
      ∀ l : ℕ, l.Prime → ∃ r : ℕ, 3 ≤ r ∧ r ≤ 8 ∧ ¬l ∣ r ∧ ¬l ∣ c*r-1 ∧
      ¬l ∣ f*(r-1)-1 ∧ ¬l ∣ f*(r-1)+1 ∧ (2*c*r)%l ≠ (2*n+1)%l) →
    ∃ c f r : ℕ, ((c=6 ∧ f=2 ∧ n%5≠4) ∨ (c=12 ∧ f=4) ∨ (c=18 ∧ f=6)) ∧
      5 ≤ r ∧ r.Prime ∧ (c*r-1).Prime ∧ (2*n+1-2*c*r).Prime ∧
      (f*(r-1)-1).Prime ∧ (f*(r-1)+1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237168_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases ex : n ∈ [3110,3375,3985,4045,4500,5160,5964,6610,10425]
  · exact exceptions n ex
  by_cases h3 : n%3=0
  · obtain ⟨c,f,r,hc,hr,hp,hl,hq,hm,hu⟩ :=
      h₂ n hn h3 (by simp at ex ⊢;omega) (fun c f cf => admissible n c f (by omega))
    apply affine (c:=c) (f:=f) (r:=r) _ _ hr hp hl hq hm hu
    · simp;omega
    · rcases hc with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have local_ok : ∀ l : ℕ, l.Prime → ∃ r : ℕ, 3 ≤ r ∧ r ≤ 8 ∧ ¬l ∣ r ∧ ¬l ∣ 2*r-1 ∧
      ¬l ∣ r-2 ∧ (4*r)%l ≠ (2*n+1)%l := by
    intro l hl
    obtain ⟨r,hr,hb,hp,hq,hm,_,he⟩ := admissible n 2 1 (by omega) l hl
    rw [one_mul,show r-1-1 = r-2 by omega] at hm
    exact ⟨r,hr,hb,hp,hq,hm,he⟩
  obtain ⟨r,hr,hp,hl,hm,hq⟩ := h₁ n hn h3 (by simp at ex ⊢;omega) local_ok
  exact affine (c:=2) (f:=1) (by simp) (by decide) hr hp hl hq
    (by rwa [one_mul,show r-1-1 = r-2 by omega]) (by rwa [one_mul,Nat.sub_add_cancel (by omega)])

end OMA.R_oeis_a237168_R1_H2_R1
