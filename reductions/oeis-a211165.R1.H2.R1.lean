import OMAReductions.R_oeis_a211165_R1

-- Reduction oeis-a211165.R1.H2.R1 of step oeis-a211165.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a211165_R1_H2_R1


open OMA.S_oeis_a211165

/- A binary additive basis on 27 progressions. The two lists separate
targets 0 and 4 modulo 6. No Fibonacci summand in either estimate. -/
def H1 : Prop := ∀ m : ℕ, 1403 ≤ m → m % 210 ∈
    [0,18,30,42,60,66,78,96,108,120,126,138,150,156,168,180,192,198] →
    ∃ p q : ℕ, p+q=m ∧ p.Prime ∧ Practical (p-1) ∧ Practical (p+1) ∧ q.Prime ∧ (q+2).Prime

def H2 : Prop := ∀ m : ℕ, 1403 ≤ m → m % 210 ∈
    [22,28,40,52,58,70,82,190,208] →
    ∃ p q : ℕ, p+q=m ∧ p.Prime ∧ Practical (p-1) ∧ Practical (p+1) ∧ q.Prime ∧ (q+2).Prime

set_option maxHeartbeats 4000000 in
lemma cover (n : ℕ) (hn : 3000 < n) :
    ∃ j : ℕ, Nat.fib j ≤ 1597 ∧
      ((n - Nat.fib j)%210 ∈ [0,18,30,42,60,66,78,96,108,120,126,138,150,156,168,180,192,198] ∨
       (n - Nat.fib j)%210 ∈ [22,28,40,52,58,70,82,190,208]) := by
  have fib : ∀ f ∈ ([0,1,2,3,5,8,13,21,34,55,89,144,233,377,610,987,1597] : List ℕ),
      f ≤ 1597 ∧ ∃ j : Fin 18, Nat.fib j.val = f := by decide +kernel
  have tab : ∀ r : Fin 210, ∃ f ∈ ([0,1,2,3,5,8,13,21,34,55,89,144,233,377,610,987,1597] : List ℕ),
      ((r.val + 1680 - f)%210 ∈ [0,18,30,42,60,66,78,96,108,120,126,138,150,156,168,180,192,198] ∨
       (r.val + 1680 - f)%210 ∈ [22,28,40,52,58,70,82,190,208]) := by decide +kernel
  obtain ⟨f,hf,h⟩ := tab ⟨n%210,by omega⟩
  obtain ⟨small,j,hj⟩ := fib f hf
  refine ⟨j.val,hj ▸ small,?_⟩
  rw [hj,show (n-f)%210 = (n%210+1680-f)%210 by omega]
  exact h

lemma positive {n p q f : ℕ} (h : P n p q f) : 0 < a n := by
  let S := {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}
  have sub : S ⊆ Set.Iic (n,n,n) := by
    rintro ⟨x,y,z⟩ ht
    have eq : x+y+z=n := ht.1
    change x ≤ n ∧ y ≤ n ∧ z ≤ n
    omega
  exact Set.ncard_pos ((Set.finite_Iic _).subset sub) |>.mpr ⟨(p,q,f),h⟩

theorem main : H1 → H2 → OMA.R_oeis_a211165_R1.H2 := by
  intro first second n hn
  obtain ⟨j,small,h⟩ := cover n hn
  have big : 1403 ≤ n - Nat.fib j := by omega
  obtain ⟨p,q,e,hp,hm,ha,hq,ht⟩ := h.elim (first _ big) (second _ big)
  exact positive (p:=p) (q:=q) (f:=Nat.fib j) ⟨by omega,hp,hm,ha,hq,ht,j,rfl⟩

end OMA.R_oeis_a211165_R1_H2_R1
