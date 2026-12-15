import OMAStatements.S_oeis_a337743

-- Credit: @YhuiYin
/- The desk notes suggest using a small coordinate of the ternary form.
   Here the normalized cores have just two residue classes. Several explicit
   families handle points outside the central sector. The two remaining
   sector-existence statements are hypotheses, not consequences of a scan. -/
namespace OMA.R_oeis_a337743_R1

def H1 : Prop := ∀ m : ℕ, (m % 4 = 1 ∨ m % 4 = 2) →
    (∀ z w : ℕ, m ≠ 1 + z^2 + w^2) → (∀ z w : ℕ, m ≠ 4 + z^2 + w^2) →
    (∀ j z w : ℕ, m ≠ 5 * (4^j)^2 + z^2 + w^2) →
    ∃ a t z w : ℕ, 2*t ≤ 4^a ∧ 5*m = (4^a)^2 + t^2 + 5*(z^2+w^2)

def H2 : Prop := ∀ m : ℕ, (m % 4 = 1 ∨ m % 4 = 2) → m ≠ 202 →
    (∀ z w : ℕ, m ≠ 1 + z^2 + w^2) → (∀ z w : ℕ, m ≠ 4 + z^2 + w^2) →
    (∀ j z w : ℕ, m ≠ 5 * (2*4^j)^2 + z^2 + w^2) →
    (∀ z w : ℕ, m ≠ 509 + z^2 + w^2) →
    ∃ a t z w : ℕ, 2*t ≤ 2*4^a ∧ 5*m = (2*4^a)^2 + t^2 + 5*(z^2+w^2)

-- The bound 2t ≤ b allows either orientation, so the form needs no sign
-- or congruence condition. Reduce modulo 5 to select the integral inverse.
lemma sector (m b t z w : ℕ) (ht : 2*t ≤ b)
    (he : 5*m = b^2 + t^2 + 5*(z^2+w^2)) :
    ∃ x y : ℕ, m = x^2 + y^2 + z^2 + w^2 ∧ x+2*y=b := by
  have hv := congrArg (fun k : ℕ => (k : ZMod 5)) he
  push_cast at hv
  rw [show (5 : ZMod 5) = 0 by decide, zero_mul, zero_mul, add_zero] at hv
  have residues : ∀ u v : ZMod 5, 0 = u^2 + v^2 → v = 2*u ∨ u = 2*v := by decide
  have hmod : t ≡ 2*b [MOD 5] ∨ b ≡ 2*t [MOD 5] := by
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact residues _ _ hv
  unfold Nat.ModEq at hmod
  rcases hmod with h | h
  · let x := (b+2*t)/5
    let y := (2*b-t)/5
    have hx : 5*x=b+2*t := by unfold x; omega
    have hy : 5*y+t=2*b := by unfold y; omega
    refine ⟨x, y, ?_, by omega⟩
    have hu : 2*x=t+y := by omega
    have hb : x+2*y=b := by omega
    nlinarith only [he, congrArg (fun r : ℕ => r^2) hb,
      congrArg (fun r : ℕ => r^2) hu,
      congrArg (fun r : ℕ => r*y) hu]
  · let x := (b-2*t)/5
    let y := (2*b+t)/5
    have hx : 5*x+2*t=b := by unfold x; omega
    have hy : 5*y=2*b+t := by unfold y; omega
    refine ⟨x, y, ?_, by omega⟩
    have hu : 2*x+t=y := by omega
    have hb : x+2*y=b := by omega
    nlinarith only [he, congrArg (fun r : ℕ => r^2) hb,
      congrArg (fun r : ℕ => r^2) hu, congrArg (fun r : ℕ => r*x) hu]

lemma core (h₁ : H1) (h₂ : H2) (m c : ℕ) (hc : c = 1 ∨ c = 2)
    (hm : m % 4 = 1 ∨ m % 4 = 2) (he : c = 2 → m ≠ 202) :
    ∃ x y z w a : ℕ, m = x^2+y^2+z^2+w^2 ∧ x+2*y = c*4^a := by
  by_contra hn
  have h1 : ∀ z w : ℕ, m ≠ 1 + z^2 + w^2 := by
    intro z w eq
    rcases hc with rfl | rfl
    · exact hn ⟨1,0,z,w,0,eq,rfl⟩
    · exact hn ⟨0,1,z,w,0,eq,rfl⟩
  have h4 : ∀ z w : ℕ, m ≠ 4 + z^2 + w^2 := by
    intro z w eq
    rcases hc with rfl | rfl
    · exact hn ⟨0,2,z,w,1,eq,rfl⟩
    · exact hn ⟨2,0,z,w,0,eq,rfl⟩
  have h5 : ∀ j z w : ℕ, m ≠ 5 * (c*4^j)^2 + z^2 + w^2 := by
    intro j z w eq
    refine hn ⟨2*(c*4^j), c*4^j,z,w,j+1,?_,?_⟩
    · rw [eq]; ring
    · rw [pow_succ]; ring
  have hs : ∃ a t z w : ℕ, 2*t ≤ c*4^a ∧
      5*m = (c*4^a)^2 + t^2 + 5*(z^2+w^2) := by
    rcases hc with rfl | rfl
    · simp only [one_mul] at h5 ⊢
      exact h₁ m hm h1 h4 h5
    · refine h₂ m hm (he rfl) h1 h4 h5 ?_
      intro z w eq
      exact hn ⟨22,5,z,w,2,eq,rfl⟩
  obtain ⟨a,t,z,w,ht,eq⟩ := hs
  obtain ⟨x,y,hsq,hxy⟩ := sector m _ t z w ht eq
  exact hn ⟨x,y,z,w,a,hsq,hxy⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337743.main := by
  intro h₁ h₂ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hbad hex
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hbad' : ¬ ∃ k r : ℕ, m = 4^k*(4*r+3) := by
        rintro ⟨k,r,rfl⟩
        exact hbad ⟨k+2,r,by rw [pow_add]; ring⟩
      have hex' : ¬ ∃ k : ℕ, m = 2^(4*k+3)*101 := by
        rintro ⟨k,rfl⟩
        refine hex ⟨k+1,?_⟩
        rw [show 4*(k+1)+3 = 4+(4*k+3) by omega, pow_add]
        ring
      obtain ⟨x,y,z,w,a,eq,lin⟩ := ih m (by omega) (by omega) hbad' hex'
      refine ⟨4*x,4*y,4*z,4*w,a+1,?_,?_⟩
      · rw [eq]; ring
      · rw [pow_succ, ← lin]; ring
    by_cases hf : 4 ∣ n
    · obtain ⟨m,rfl⟩ := hf
      have h3 : m % 4 ≠ 3 := fun h => hbad ⟨1,m/4,by norm_num; omega⟩
      have h202 : m ≠ 202 := by
        rintro rfl
        exact hex ⟨0,rfl⟩
      obtain ⟨x,y,z,w,a,eq,lin⟩ := core h₁ h₂ m 2 (by omega) (by omega) (fun _ => h202)
      refine ⟨2*x,2*y,2*z,2*w,a+1,?_,?_⟩
      · rw [eq]; ring
      · rw [pow_succ]; omega
    · have h3 : n % 4 ≠ 3 := fun h => hbad ⟨0,n/4,by norm_num; omega⟩
      simpa only [one_mul] using core h₁ h₂ n 1 (by omega) (by omega) (by omega)

end OMA.R_oeis_a337743_R1
