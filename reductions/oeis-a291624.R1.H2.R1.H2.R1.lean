import OMAReductions.R_oeis_a291624_R1_H2_R1

-- Reduction oeis-a291624.R1.H2.R1.H2.R1 of step oeis-a291624.R1.H2.R1.H2
-- Credit: @kimihiro64

namespace OMA.R_oeis_a291624_R1_H2_R1_H2_R1

private theorem prime_triple (p : ℕ) (hp : p ∈ ([7, 13, 19, 43, 103] : List ℕ)) :
    Nat.Prime p ∧ Nat.Prime (p-2) ∧ Nat.Prime (p+4) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem shifted_squares (c v : ℕ) (hc : c ∈ ({2, 5, 6, 10, 13, 14, 17, 21, 22, 25, 26, 33, 34, 37, 38, 41, 42, 49, 50, 53, 54, 58, 62, 65} : Finset ℕ)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = (c+v^2) ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,1,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨2,0,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨1,1,2,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨1,3,0,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,2,0,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨2,3,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨0,4,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨4,2,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,2,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨4,0,3,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨5,1,0,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨5,2,2,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,0,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨1,6,0,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨6,1,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨5,4,0,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨4,5,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨7,0,0,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨0,7,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨6,4,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨7,1,2,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨7,3,0,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨2,3,7,v,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨8,0,1,v,by norm_num,by norm_num,by norm_num,by norm_num⟩

private theorem block (b : ℕ) (T : Array ℕ)
    (h : ∀ i : Fin 64, (b+i.val) % 4 = 0 ∨
      let a := T[i.val]?.getD 0
      let x := a % 64
      let y := a / 64 % 64
      let z := a / 4096 % 64
      let w := a / 262144
      x^2+y^2+z^2+w^2 = b+i ∧ (x+2*y+5*z) ∈ ([7, 13, 19, 43, 103] : List ℕ))
    (n : ℕ) (hlo : b ≤ n) (hhi : n < b+64) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4) := by
  let i : Fin 64 := ⟨n-b,by omega⟩
  have hi : b+(i.val : ℕ) = n := by dsimp [i]; omega
  have hh := h i
  rw [hi] at hh
  rcases hh with hbad | hh
  · exact False.elim (h4 (Nat.dvd_of_mod_eq_zero hbad))
  · dsimp only at hh
    exact ⟨_,_,_,_,hh.1,prime_triple _ hh.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block0 (n : ℕ) (hlo : 401 ≤ n) (hhi : n < 465) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4) := by
  let T : Array ℕ := #[2634128,5247040,3932365,0,5246978,5251137,3417027,0,4718729,4980743,4456523,0,5243011,5247170,4988999,0,5247232,787715,4980935,0,5247108,3936270,795091,0,4194317,5242949,1839824,0,4722826,4718921,2892367,0,5251205,5243203,4981189,0,5243265,5247046,1319379,0,5243141,2359315,5509184,0,1574147,5509122,5513281,0,5242887,5247424,5505217,0,4198414,5505155,5509314,0,1573775,4456461,3407953,0,2621459,5509252,5513411,0]
  have h : ∀ i : Fin 64, (401+i.val) % 4 = 0 ∨
      let a := T[i.val]?.getD 0
      let x := a % 64
      let y := a / 64 % 64
      let z := a / 4096 % 64
      let w := a / 262144
      x^2+y^2+z^2+w^2 = 401+i ∧ (x+2*y+5*z) ∈ ([7, 13, 19, 43, 103] : List ℕ) := by
    decide +kernel
  exact block 401 T h n hlo hhi h4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block1 (n : ℕ) (hlo : 465 ≤ n) (hhi : n < 529) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4) := by
  let T : Array ℕ := #[5246984,4984970,5505093,0,3678861,4722764,3941067,0,5243395,5243333,5505347,0,2622475,5505409,5509190,0,8597,5505285,4980811,0,5243017,5771328,1893067,0,5771266,5505031,5509568,0,4718605,5767361,5513287,0,5767299,5771458,5505223,0,5771520,4718797,274646,0,5771396,5509128,4984908,0,5779460,5767237,4465479,0,4210959,5505539,3932241,0,5775493,5767491,5005387,0,5767553,5242955,5505601,0,5767429,5505161,4465603,0]
  have h : ∀ i : Fin 64, (465+i.val) % 4 = 0 ∨
      let a := T[i.val]?.getD 0
      let x := a % 64
      let y := a / 64 % 64
      let z := a / 4096 % 64
      let w := a / 262144
      x^2+y^2+z^2+w^2 = 465+i ∧ (x+2*y+5*z) ∈ ([7, 13, 19, 43, 103] : List ℕ) := by
    decide +kernel
  exact block 465 T h n hlo hhi h4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block2 (n : ℕ) (hlo : 529 ≤ n) (hhi : n < 593) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4) := by
  let T : Array ℕ := #[4203149,4980749,6033472,0,5767175,6033410,6037569,0,5243147,5775431,6029505,0,1573651,6029443,6033602,0,2105749,6033664,5505353,0,5771272,6033540,6037699,0,4718735,6041604,6029381,0,3670035,5767621,270679,0,1064983,6037637,5505099,0,3146639,6029697,6033478,0,5242893,6029573,6033732,0,3671051,1315350,323922,0,3686547,6029319,4456529,0,6295554,6299713,6037575,0,1577494,6291649,6029511,0,6291587,6295746,6058178,0]
  have h : ∀ i : Fin 64, (529+i.val) % 4 = 0 ∨
      let a := T[i.val]?.getD 0
      let x := a % 64
      let y := a / 64 % 64
      let z := a / 4096 % 64
      let w := a / 262144
      x^2+y^2+z^2+w^2 = 529+i ∧ (x+2*y+5*z) ∈ ([7, 13, 19, 43, 103] : List ℕ) := by
    decide +kernel
  exact block 529 T h n hlo hhi h4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block3 (n : ℕ) (hlo : 593 ≤ n) (hhi : n < 657) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4) := by
  let T : Array ℕ := #[6295808,6033416,3933257,0,6295684,6299843,4465231,0,6303748,6291525,6029765,0,2622227,5767243,1843543,0,6299781,5505037,6029889,0,6291841,6029449,4993486,0,6291717,6295876,5505229,0,5767435,2105687,2896086,0,6291463,6296000,6557760,0,5243023,6557698,6561857,0,524951,6291655,6553793,0,4210835,6553731,6557890,0,6295560,6557952,2360021,0,1049239,6557828,6561987,0,6291971,4456467,6553669,0,5767181,1311383,1881166,0]
  have h : ∀ i : Fin 64, (593+i.val) % 4 = 0 ∨
      let a := T[i.val]?.getD 0
      let x := a % 64
      let y := a / 64 % 64
      let z := a / 4096 % 64
      let w := a / 262144
      x^2+y^2+z^2+w^2 = 593+i ∧ (x+2*y+5*z) ∈ ([7, 13, 19, 43, 103] : List ℕ) := by
    decide +kernel
  exact block 593 T h n hlo hhi h4

theorem checked_interval (n : ℕ) (hlo : 400 < n) (hhi : n ≤ 656) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4) := by
  by_cases h0 : n < 465
  · exact block0 n (by omega) h0 h4
  by_cases h1 : n < 529
  · exact block1 n (by omega) h1 h4
  by_cases h2 : n < 593
  · exact block2 n (by omega) h2 h4
  exact block3 n (by omega) (by omega) h4

def H1 : Prop :=
  ∀ n : ℕ, 656 < n → ¬ 4 ∣ n → Even n →
    (¬ ∃ c ∈ ({2, 5, 6, 10, 13, 14, 17, 21, 22, 25, 26, 33, 34, 37, 38, 41, 42, 49, 50, 53, 54, 58, 62, 65} : Finset ℕ), ∃ w : ℕ, n = c+w^2) →
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4)

def H2 : Prop :=
  ∀ n : ℕ, 656 < n → ¬ 4 ∣ n → Odd n →
    (¬ ∃ c ∈ ({2, 5, 6, 10, 13, 14, 17, 21, 22, 25, 26, 33, 34, 37, 38, 41, 42, 49, 50, 53, 54, 58, 62, 65} : Finset ℕ), ∃ w : ℕ, n = c+w^2) →
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4)

theorem main : H1 → H2 → OMA.R_oeis_a291624_R1_H2_R1.H2 := by
  intro h1 h2 n hn hn1 h4
  by_cases hsmall : n ≤ 656
  · exact checked_interval n hn hsmall h4
  by_cases hs : ∃ c ∈ ({2, 5, 6, 10, 13, 14, 17, 21, 22, 25, 26, 33, 34, 37, 38, 41, 42, 49, 50, 53, 54, 58, 62, 65} : Finset ℕ), ∃ w : ℕ, n = c+w^2
  · obtain ⟨c,hc,w,rfl⟩ := hs
    exact shifted_squares c w hc
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n (by omega) h4 he hs
  · exact h2 n (by omega) h4 ho hs

end OMA.R_oeis_a291624_R1_H2_R1_H2_R1
