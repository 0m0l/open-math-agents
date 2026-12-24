import OMAStatements.S_oeis_a389148

/-!
For a semiprime n = a*p with 13 ≤ a < p, exclude a representation
by two consecutive pairs and a final factorial below p. The remaining
density estimate asks that almost all semiprimes have this shape and
that every representation would have to consist of such pairs.
-/

namespace OMA.R_oeis_a389148_R1

open Filter OMA.S_oeis_a389148
open scoped Topology

def H1 : Prop :=
  ∀ a p c b m d : ℕ, a.Prime → p.Prime → 13 ≤ a → a < p →
    c < p → b+1 = m → m < a*p → d+1 = a*p →
    ¬ IsSquare (c.factorial * b.factorial * m.factorial * d.factorial * (a*p).factorial)

def H2 : Prop :=
  Tendsto (fun X : ℕ =>
    (countUpTo (fun n => ∃ a p : ℕ, a.Prime ∧ p.Prime ∧ 13 ≤ a ∧ a < p ∧ n = a*p ∧
      ∀ c b m d : ℕ, 0 < c → c < b → b < m → m < d → d < n →
        IsSquare (c.factorial * b.factorial * m.factorial * d.factorial * n.factorial) →
        c < p ∧ b+1 = m ∧ d+1 = n) X : ℝ) / (countUpTo semiprime X : ℝ)) atTop (𝓝 1)

private theorem monoCount {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (X : ℕ) :
    (countUpTo P X : ℝ) / countUpTo semiprime X ≤ (countUpTo Q X : ℝ) / countUpTo semiprime X := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  classical
  unfold countUpTo
  apply Finset.card_le_card
  intro n hn
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨a,h n b⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389148.main := by
  intro exclude density
  unfold H2 at density
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le density tendsto_const_nhds
  · apply monoCount
    rintro n ⟨a,p,ha,hp,big,le,rfl,force⟩
    have lt : a < a*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt ha.pos
    refine ⟨⟨a,p,ha,hp,rfl⟩,by omega,?_,?_⟩
    · intro prime
      exact lt.ne ((Nat.prime_dvd_prime_iff_eq ha prime).mp (dvd_mul_right a p))
    · rintro ⟨c,b,m,d,hc,cb,bm,md,dn,sq⟩
      obtain ⟨small,left,right⟩ := force c b m d hc cb bm md dn sq
      exact exclude a p c b m d ha hp big le small left (md.trans dn) right sq
  · intro X
    exact (monoCount (P := fun n => semiprime n ∧ inSequence n) (Q := semiprime)
      (fun _ h => h.1) X).trans (div_self_le_one _)

end OMA.R_oeis_a389148_R1
