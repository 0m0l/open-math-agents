import OMAReductions.R_mo_388795_R2

/-! A width-50 counterexample must make all fifteen explicitly listed quadratic
values prime at once. Only twelve simultaneous classes modulo 1020, 19 and
23 can remain. The period computation below follows the parent reduction.
The two classes modulo 1020 alone were also identified in reduction R3. -/

namespace OMA.R_mo_388795_R2_H1_R1

open OMA.S_mo_388795

private def value (n : ℕ) := (n^2-n+4)/2
private def offsets366 : Finset ℕ := {0,1,4,9,13,16,21,24,25,28,33,36,40,45,49}
private def offsets606 : Finset ℕ := {0,4,9,13,16,21,24,25,28,33,36,40,45,48,49}

private theorem periodic (n d : ℕ) (hd : 0 < d) : ((n ^ 2 - n + 4) / 2) % d = (((n%(2*d)) ^ 2 - (n%(2*d)) + 4) / 2) % d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n<2*d
    · rw [Nat.mod_eq_of_lt hlt]
    let b := n-2*d
    have he : n=b+2*d := by dsimp [b]; omega
    have hb : b<n := by dsimp [b]; omega
    have hsq : b≤b^2 := Nat.le_self_pow (by decide : 2≠0) b
    have hsq' : n≤n^2 := Nat.le_self_pow (by decide : 2≠0) n
    have heq : n^2-n+4 = (b^2-b+4)+2*(d*(2*b+2*d-1)) := by
      have h₁ := Nat.sub_add_cancel hsq
      have h₂ := Nat.sub_add_cancel hsq'
      have h₃ : 2*b+2*d-1+1 = 2*b+2*d := by omega
      rw [he] at h₂ ⊢
      nlinarith [congrArg (fun z : ℕ => 2*d*z) h₃]
    have shift : ((n ^ 2 - n + 4) / 2) = ((b ^ 2 - b + 4) / 2) + d*(2*b+2*d-1) := by rw [heq]; omega
    have per : n%(2*d)=b%(2*d) := by rw [he,Nat.add_mod_right]
    rw [shift,Nat.add_mul_mod_self_left,per,ih b hb]


private def slots (r : ℕ) : Finset ℕ :=
  (Finset.range 50).filter fun j => (value (r+j)).Coprime 510

private lemma periodic' (n a j m : ℕ) (hm : 0 < m) (he : a = n%(2*m)) :
    value (n+j)%m = value (a+j)%m := by
  have hh : (n+j)%(2*m)=(a+j)%(2*m) := by rw [he, Nat.mod_add_mod]
  exact (periodic _ m hm).trans ((congrArg (fun x => value x % m) hh).trans (periodic _ m hm).symm)

private lemma large (n : ℕ) (hn : 10 ≤ n) : 23 < value n := by
  have hh := Nat.mul_le_mul_right n hn
  unfold value
  rw [sq]
  omega

private lemma coprime510 {v : ℕ} (h : 23 < v) (hp : v.Prime) : v.Coprime 510 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  change v ∣ (2*3*5*17) at hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · rcases hp.dvd_mul.mp hd with hd | hd
    · rcases hp.dvd_mul.mp hd with hd | hd <;> have := Nat.le_of_dvd (by decide) hd <;> omega
    · have := Nat.le_of_dvd (by decide) hd; omega
  · have := Nat.le_of_dvd (by decide) hd; omega

private lemma toSlot {a j r : ℕ} (ha : 10 ≤ a) (hj : j<50) (he : r=a%1020)
    (hp : (value (a+j)).Prime) : j ∈ slots r := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hj, ?_⟩
  have h := coprime510 (large (a+j) (by omega)) hp
  have p := periodic' a r j 510 (by decide) he
  change Nat.gcd _ _ = 1 at h ⊢
  rwa [Nat.gcd_comm, Nat.gcd_rec, ← p, ← Nat.gcd_rec, Nat.gcd_comm]

private def killed (r s p : ℕ) : Prop := ∃ j ∈ slots r, value (s+j)%p=0
private instance (r s p : ℕ) : Decidable (killed r s p) := by unfold killed; infer_instance

private lemma killActual {a r s p : ℕ} (ha : 10 ≤ a) (hp : 1<p) (hp' : p≤23)
    (hs : s=a%(2*p)) (h : killed r s p) : ∃ j∈slots r, ¬ (value (a+j)).Prime := by
  obtain ⟨j,hj,hzero⟩ := h
  refine ⟨j,hj,fun hprim => ?_⟩
  have hv := large (a+j) (by omega)
  have := periodic' a s j p (by omega) hs
  have dvd := Nat.dvd_of_mod_eq_zero (this.trans hzero)
  rcases (Nat.dvd_prime hprim).mp dvd with h | h
  · omega
  · omega

private def rs : Finset ℕ := {306,366,606,666}
private def viable19 (r s : ℕ) : Prop :=
  (r=366 ∧ s%19 ∈ ({1,18} : Finset ℕ)) ∨ (r=606 ∧ s%19 ∈ ({8,10} : Finset ℕ))
private instance (r s : ℕ) : Decidable (viable19 r s) := by unfold viable19; infer_instance

private lemma atMost {a r : ℕ} (ha : 10 ≤ a) (hr : r=a%1020) (hc : (slots r).card=15)
    (h : ∃ j ∈ slots r, ¬ (value (a+j)).Prime) : C a (a+49) ≤ 14 := by
  obtain ⟨bad,hb,hp⟩ := h
  have bound : C a (a+49) ≤ ((slots r).erase bad).card := by
    apply Finset.card_le_card_of_injOn (fun n => n-a)
    · intro n hn
      obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
      have e : a+(n-a) = n := by omega
      change n-a ∈ (slots r).erase bad
      apply Finset.mem_erase.mpr
      refine ⟨?_, toSlot ha (by omega) hr (by simpa only [e, value] using hprime)⟩
      intro ht
      apply hp
      rw [← ht,e]
      exact hprime
    · intro i hi j hj he
      have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      have h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      dsimp at he
      omega
  simpa [Finset.card_erase_of_mem hb,hc] using bound

/-- The finite obstruction table for the two auxiliary sieve primes. -/
def H1 : Prop :=
  let value := fun n : ℕ => (n^2-n+4)/2
  let slots := fun r : ℕ => (Finset.range 50).filter fun j => (value (r+j)).Coprime 510
  let killed := fun r s p : ℕ => ∃ j ∈ slots r, value (s+j)%p=0
  (∀ r ∈ ({306,366,606,666} : Finset ℕ), ∀ s : Fin 38,
    ((r=366 ∧ s.val%19 ∈ ({1,18} : Finset ℕ)) ∨
     (r=606 ∧ s.val%19 ∈ ({8,10} : Finset ℕ))) ∨ killed r s.val 19) ∧
  (∀ r ∈ ({366,606} : Finset ℕ), ∀ s : Fin 46,
    s.val%23 ∈ ({10,11,22} : Finset ℕ) ∨ killed r s.val 23)

/-- At starts congruent to 366, these fifteen values cannot all be prime. -/
def H2 : Prop := ∀ a : ℕ, a%1020=366 → a%19 ∈ ({1,18} : Finset ℕ) →
  a%23 ∈ ({10,11,22} : Finset ℕ) → ∃ j ∈ ({0,1,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ), ¬ ((((a+j)^2-(a+j)+4)/2)).Prime

/-- At starts congruent to 606, these fifteen values cannot all be prime. -/
def H3 : Prop := ∀ a : ℕ, a%1020=606 → a%19 ∈ ({8,10} : Finset ℕ) →
  a%23 ∈ ({10,11,22} : Finset ℕ) → ∃ j ∈ ({0,4,9,13,16,21,24,25,28,33,36,40,45,48,49} : Finset ℕ), ¬ ((((a+j)^2-(a+j)+4)/2)).Prime

theorem main : H1 → H2 → H3 → OMA.R_mo_388795_R2.H1 := by
  intro hs h₁ h₂ a _ hr
  obtain ⟨residues19,residues23⟩ := hs
  let r := a%1020
  change r ∈ rs at hr
  have rr : r=a%1020 := rfl
  have hrge : 10≤r := by
    have fixed : ∀ i∈rs, 10 ≤ i := by decide
    exact fixed r hr
  have base : 10≤a := hrge.trans (Nat.mod_le _ _)
  have card : ∀ i∈rs, (slots i).card=15 := by decide +kernel
  apply atMost base rr (card r hr)
  have s19 := residues19 r hr ⟨a%38,Nat.mod_lt _ (by decide)⟩
  rcases s19 with good | bad
  · have m19 : a%38%19=a%19 := Nat.mod_mod_of_dvd _ (by decide)
    change (r=366 ∧ a%38%19 ∈ _) ∨ (r=606 ∧ a%38%19 ∈ _) at good
    rw [m19] at good
    have pair : r ∈ ({366,606} : Finset ℕ) := by
      rcases good with h | h <;> simp [h.1]
    have s23 := residues23 r pair ⟨a%46,Nat.mod_lt _ (by decide)⟩
    rcases s23 with rem | bad
    · change a%46%23 ∈ ({10,11,22} : Finset ℕ) at rem
      rw [Nat.mod_mod_of_dvd _ (by decide : 23 ∣ 46)] at rem
      rcases good with ⟨er,h19⟩ | ⟨er,h19⟩
      · have result := h₁ a (rr.symm.trans er) h19 rem
        rwa [er,show slots 366=offsets366 by decide +kernel]
      · have result := h₂ a (rr.symm.trans er) h19 rem
        rwa [er,show slots 606=offsets606 by decide +kernel]
    · exact killActual base (by decide : 1<23) (by decide) rfl bad
  · exact killActual base (by decide : 1<19) (by decide) rfl bad

end OMA.R_mo_388795_R2_H1_R1
