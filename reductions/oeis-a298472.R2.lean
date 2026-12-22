import OMAStatements.S_oeis_a298472

-- Reduction oeis-a298472.R2 of A298472: Numbers n such that n and n-1 are both nontrivial binomial coefficients.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a298472_R2

/-- A quadratic row bound at fixed displacement in the two normalized indices. -/
def H1 : Prop := ∀ n k m l : ℕ, 2 ≤ k → 2*k ≤ n → 2 ≤ l → 2*l ≤ m →
  n.choose k = m.choose l + 1 →
  let D := max (max (n-m) (m-n)) (max (max (k-l) (l-k)) (max ((n-k)-(m-l)) ((m-l)-(n-k))))
  max n m ≤ 4*(2*D+1)^2+4

/-- Exclude unlisted neighbors among the quadratically separated normalized pairs. -/
def H2 : Prop := ∀ n k m l : ℕ, 2 ≤ k → 2*k ≤ n → 2 ≤ l → 2*l ≤ m →
  n.choose k = m.choose l + 1 →
  let D := max (max (n-m) (m-n)) (max (max (k-l) (l-k)) (max ((n-k)-(m-l)) ((m-l)-(n-k))))
  max n m ≤ 4*(2*D+1)^2+4 → n.choose k ∈ ({21,36,56,253,496,561,1771,2926,3655,5985,
    26335,2895621,2919736,6471003,21474181,48792381,346700278,402073903,1260501229261,
    12864662659597529} : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298472.main := by
  intro sep rem
  have norm {x : ℕ} (hx : OMA.S_oeis_a298472.IsNontrivialBinomial x) :
      ∃ n k : ℕ, 2 ≤ k ∧ 2*k ≤ n ∧ x = n.choose k := by
    obtain ⟨n,k,hk,hkn,rfl⟩ := hx
    by_cases h : 2*k ≤ n
    · exact ⟨n,k,hk,h,rfl⟩
    · exact ⟨n,n-k,by omega,by omega,(Nat.choose_symm (by omega)).symm⟩
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨n,k,hk,hn,e⟩ := norm hx.1
    obtain ⟨m,l,hl,hm,f⟩ := norm hx.2
    have hp := Nat.choose_pos (show k ≤ n by omega)
    have h : n.choose k = m.choose l+1 := by omega
    exact e ▸ rem n k m l hk hn hl hm h (sep n k m l hk hn hl hm h)
  · intro x hx
    let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(21,7,2,6,3),(36,9,2,7,3),(56,8,3,11,2),
      (253,23,2,10,5),(496,32,2,12,4),(561,34,2,16,3),(1771,23,3,60,2),(2926,77,2,27,3),
      (3655,86,2,29,3),(5985,21,4,34,3),(26335,230,2,22,5),(2895621,2407,2,260,3),
      (2919736,2417,2,93,4),(6471003,3598,2,62,5),(21474181,6554,2,28,11),
      (48792381,9879,2,665,3),(346700278,26333,2,135,5),(402073903,28358,2,139,5),
      (1260501229261,1587767,2,19630,3),(12864662659597529,425779,3,160403633,2)]
    have hc : W.all (fun (v,n,k,m,l) => decide (2 ≤ k ∧ k+2 ≤ n ∧ v = Nat.fast_choose n k ∧
        2 ≤ l ∧ l+2 ≤ m ∧ v-1 = Nat.fast_choose m l)) = true := by decide +kernel
    have hx' : x ∈ W.map Prod.fst := by
      simpa only [W,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
        Set.mem_insert_iff,Set.mem_singleton_iff] using hx
    obtain ⟨⟨v,n,k,m,l⟩,hw,rfl⟩ := List.mem_map.mp hx'
    have ht := List.all_eq_true.mp hc _ hw
    simp only [decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ht
    exact ⟨⟨n,k,ht.1,ht.2.1,ht.2.2.1⟩,⟨m,l,ht.2.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2⟩⟩

end OMA.R_oeis_a298472_R2
