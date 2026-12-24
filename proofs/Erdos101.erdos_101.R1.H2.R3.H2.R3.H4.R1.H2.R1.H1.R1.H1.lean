import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1_H1_R1

/-! A shared third coordinate determines a quartic incidence, and its
smaller-root condition makes the projection of ordered collisions injective. -/

open Finset
open scoped Classical

private def pairSum (p : ℝ × ℝ) : ℝ := p.1 + p.2

private def constantTerm (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 - 1

/-- The resultant of the two monic quadratics in the common coordinate. -/
private def resultant (p q : ℝ × ℝ) : ℝ :=
  let s := pairSum p - pairSum q
  let k := constantTerm q - constantTerm p
  k ^ 2 + pairSum p * s * k + constantTerm p * s ^ 2

/-- For fixed first coordinates of p and q this is a plane curve in their
second coordinates. Equal sums are excluded to discard the diagonal. -/
private noncomputable def incidences (X : Finset ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter fun e =>
    e.1.1 < e.1.2 ∧ e.2.1 < e.2.2 ∧ pairSum e.1 ≠ pairSum e.2 ∧ resultant e.1 e.2 = 0

private noncomputable def triples (X : Finset ℝ) : Finset ((ℝ × ℝ) × ℝ) :=
  ((X ×ˢ X) ×ˢ X).filter fun z =>
    let a := z.1.1
    let b := z.1.2
    let c := z.2
    a < b ∧ b < c ∧ c < -(a + b + c) ∧ -(a + b + c) ∈ X ∧
      a ^ 2 + b ^ 2 + c ^ 2 + (a + b + c) ^ 2 = 2

/-- The smaller root of the completion quadratic is the admissible third coordinate. -/
private def lowerRoot (p : ℝ × ℝ) (c : ℝ) : Prop :=
  p.1 < p.2 ∧ c < -(pairSum p + c) ∧ c ^ 2 + pairSum p * c + constantTerm p = 0

private noncomputable def fiber (X : Finset ℝ) (c : ℝ) :=
  (X ×ˢ X).filter fun p => lowerRoot p c

private theorem lower_unique {p : ℝ × ℝ} {c t : ℝ}
    (h : lowerRoot p c) (k : lowerRoot p t) : c = t := by
  obtain ⟨_, hc, he⟩ := h
  obtain ⟨_, ht, hf⟩ := k
  have hz : (c - t) * (c + t + pairSum p) = 0 := by nlinarith only [he, hf]
  rcases mul_eq_zero.mp hz with h | h <;> linarith

private theorem same_sum {p q : ℝ × ℝ} {c : ℝ} (hp : lowerRoot p c)
    (hq : lowerRoot q c) (hs : pairSum p = pairSum q) : p = q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨u,v⟩
  obtain ⟨hab, _, he⟩ := hp
  obtain ⟨huv, _, hf⟩ := hq
  rw [hs] at he
  have hk : constantTerm (a,b) = constantTerm (u,v) := by linarith
  change a + b = u + v at hs
  dsimp only [constantTerm] at hk
  have hprod : a * b = u * v := by
    have hsq := congrArg (fun z : ℝ => z ^ 2) hs
    nlinarith only [hk, hsq]
  have hz : (a - u) * (a - v) = 0 := by
    have hmul := congrArg (fun z : ℝ => a * z) hs
    nlinarith only [hprod, hmul]
  rcases mul_eq_zero.mp hz with h | h
  · exact Prod.ext (by linarith) (by linarith)
  · change a < b at hab
    change u < v at huv
    linarith

private theorem shared_root {p q : ℝ × ℝ} {c : ℝ}
    (hp : lowerRoot p c) (hq : lowerRoot q c) : resultant p q = 0 := by
  have he := hp.2.2
  have hf := hq.2.2
  have hk : constantTerm q - constantTerm p = (pairSum p - pairSum q) * c := by
    nlinarith only [he, hf]
  dsimp only [resultant]
  rw [hk]
  calc
    _ = (c ^ 2 + pairSum p * c + constantTerm p) * (pairSum p - pairSum q) ^ 2 := by ring
    _ = 0 := by rw [he]; ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1_H1_R1.H1 := by
  intro X
  let F := fiber X
  let P := X ×ˢ X
  let A := X.sigma F
  let B := X.sigma (fun c => F c ×ˢ F c)
  have ht : (triples X).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun z : (ℝ × ℝ) × ℝ => Sigma.mk z.2 z.1)
    · rintro ⟨⟨a,b⟩,c⟩ hz
      obtain ⟨hm, hab, _, hc, _, he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hp, hcx⟩ := Finset.mem_product.mp hm
      apply Finset.mem_sigma.mpr
      refine ⟨hcx, Finset.mem_filter.mpr ⟨hp, hab, hc, ?_⟩⟩
      change c ^ 2 + (a + b) * c + (a ^ 2 + a * b + b ^ 2 - 1) = 0
      change a ^ 2 + b ^ 2 + c ^ 2 + (a + b + c) ^ 2 = 2 at he
      nlinarith only [he]
    · rintro ⟨p,c⟩ _ ⟨q,t⟩ _ hh
      exact Prod.ext (congrArg (fun z : Σ _ : ℝ, ℝ × ℝ => z.2) hh)
        (congrArg Sigma.fst hh)
  have hb : B.card ≤ (P.diag ∪ incidences X).card := by
    apply Finset.card_le_card_of_injOn (fun z : Σ _ : ℝ, (ℝ × ℝ) × (ℝ × ℝ) => z.2)
    · rintro ⟨c,p,q⟩ hz
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hz).2
      obtain ⟨hpX, hpc⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqX, hqc⟩ := Finset.mem_filter.mp hq
      by_cases eq : pairSum p = pairSum q
      · exact Finset.mem_union_left _ (Finset.mem_diag.mpr ⟨hpX, same_sum hpc hqc eq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hpX, hqX⟩, hpc.1, hqc.1, eq, shared_root hpc hqc⟩)
    · rintro ⟨c,z⟩ hz ⟨t,w⟩ hw hzw
      change z = w at hzw
      subst w
      have hc : lowerRoot z.1 c :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hz).2).1).2
      have ht' : lowerRoot z.1 t :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hw).2).1).2
      cases lower_unique hc ht'
      rfl
  have hsize : B.card ≤ X.card ^ 2 + (incidences X).card := by
    calc
      B.card ≤ P.diag.card + (incidences X).card := hb.trans (Finset.card_union_le ..)
      _ = _ := by simp [P, sq]
  calc
    (triples X).card ^ 2 ≤ A.card ^ 2 := Nat.pow_le_pow_left ht _
    _ ≤ X.card * B.card := by
      simpa [A, B, Finset.card_sigma, Finset.card_product, sq] using
        (sq_sum_le_card_mul_sum_sq (s := X) (f := fun c => (F c).card))
    _ ≤ _ := Nat.mul_le_mul_left _ hsize
