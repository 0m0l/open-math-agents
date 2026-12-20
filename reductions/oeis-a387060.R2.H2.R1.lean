import OMAReductions.R_oeis_a387060_R2

/-!
A387060. The first step controls the lower trace even modulo prime divisors.
The remaining upper trace condition is needed only for prime lower neighbors.
-/

namespace OMA.R_oeis_a387060_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k%6=3 →
    let q : ℕ := 16*3^k-1
    let t : ℤ := 4*3^((k+1)/2)
    let z := ((fun z : ℤ × ℤ => (z.1^3 - 3*z.1*z.2^2, z.2^3))^[k-1]) (56447,28561)
    q.Coprime (z.1 + t*z.2).natAbs ∧
      (¬ q.Coprime (z.1 - t*z.2).natAbs → q.Prime)

def H2 : Prop :=
  ∀ k : ℕ, 30000 < k → k%6=3 → Nat.Prime (16*3^k-1) →
    let z := ((fun z : ℤ × ℤ => (z.1^3 - 3*z.1*z.2^2, z.2^3))^[k-1]) (56447,28561)
    ¬ ((16:ℤ)*3^k+1) ∣ z.1 - z.2

lemma separate {c t x y v : ℤ} {q : ℕ} (hc : ∃ d : ℤ, c=2*d)
    (hq : c-1=(q:ℤ)) (big : 1 < q)
    (h : (c+1)*(c-1) ∣ 2*x - v*(t*(c+1) - (c-1))*y) :
    (c+1 ∣ x-v*y) ∧ ¬ q.Coprime (x-v*t*y).natAbs := by
  obtain ⟨d,hd⟩ := hc
  obtain ⟨a,ha⟩ := h
  have hp : IsCoprime (c+1) 2 := ⟨1,-d,by rw [hd];ring⟩
  have hm : IsCoprime (c-1) 2 := ⟨-1,d,by rw [hd];ring⟩
  constructor
  · apply hp.dvd_of_dvd_mul_left
    exact ⟨(c-1)*a-(v-v*t)*y,by linear_combination ha⟩
  · have e : c-1 ∣ x-v*t*y := by
      apply hm.dvd_of_dvd_mul_left
      exact ⟨(c+1)*a-(v-v*t)*y,by linear_combination ha⟩
    rw [hq,Int.natCast_dvd] at e
    intro cop
    exact (ne_of_gt big) (cop.eq_one_of_dvd e)

theorem main : H1 → H2 → OMA.R_oeis_a387060_R2.H2 := by
  intro low up k h hk c t z v hv hit
  have b : 27 ≤ 3^k := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤k)
  have q : c-1 = ((16*3^k-1:ℕ):ℤ) := by
    dsimp only [c]
    rw [Int.natCast_sub (by omega : 1≤16*3^k)]
    push_cast
    rfl
  have pair := separate (c:=c) (t:=t) (x:=z.1) (y:=z.2) (v:=v)
    ⟨8*3^k,by dsimp only [c];ring⟩ q (by omega) hit
  obtain ⟨pos,neg⟩ := pair
  rcases hv with rfl|rfl
  · rw [one_mul] at neg pos
    exact up k h hk ((low k hk).2 neg) pos
  · rw [neg_one_mul,neg_mul,sub_neg_eq_add] at neg
    exact neg (low k hk).1

end OMA.R_oeis_a387060_R2_H2_R1
