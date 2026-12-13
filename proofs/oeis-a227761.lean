import OMAStatements.S_oeis_a227761

open OMA.S_oeis_a227761

namespace OMA.P_oeis_a227761

def bits (l s : ℕ) := List.replicate (l-s) 0 ++ List.replicate s 1

lemma bits_len {l s : ℕ} (h : s ≤ l) : (bits l s).length = l := by
  simp [bits]; omega

lemma bits_sum (l s : ℕ) : (bits l s).sum = s := by simp [bits]

lemma bits_sorted (l s : ℕ) : (bits l s).Pairwise (· ≤ ·) := by
  simp [bits, List.pairwise_append, List.pairwise_replicate]

lemma bits_bound {l s x : ℕ} (h : x ∈ bits l s) : x ≤ 1 := by
  simp [bits, List.mem_replicate] at h
  omega

lemma chain_bound (ds : List ℕ) (a : ℕ) (h : ∀ x ∈ ds, x ≤ 2) :
    List.IsChain (fun a b : ℕ => b ≤ a+2) (a :: ds) := by
  induction ds generalizing a with
  | nil => simp
  | cons b ds ih =>
    rw [List.isChain_cons_cons]
    exact ⟨by have := h b (by simp); omega, ih b (fun x hx => h x (by simp [hx]))⟩

lemma positive_bound (ds : List ℕ) (h : ∀ x ∈ ds, 1 ≤ x)
    (hs : ds.sum ≤ ds.length + 1) : ∀ x ∈ ds, x ≤ 2 := by
  induction ds with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => h x (by simp [hx])
    have hl := List.length_le_sum_of_one_le t ht
    simp only [List.sum_cons, List.length_cons] at hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih ht (by omega) x hx

lemma small_sum (n M : ℕ) (ds : List ℕ) (hp : PartitionCode n M ds)
    (hm : ∀ N es, PartitionCode n N es → ¬ codeBefore N es M ds) :
    ds.sum ≤ ds.length := by
  obtain ⟨hM, _, hb, hn⟩ := hp
  by_contra! h
  let k := ds.length + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hmul (r : ℕ) : (M-1)*r+r = M*r := by
    calc
      _ = ((M-1)+1)*r := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ M by omega)]
  have hn₁ : k ≤ n := by
    have hh := List.sum_le_card_nsmul ds (M-1) (fun x hx => Nat.le_sub_one_of_lt (hb x hx))
    simp only [nsmul_eq_mul] at hh
    change ds.sum ≤ ds.length * (M-1) at hh
    rw [Nat.mul_comm ds.length (M-1)] at hh
    have hml := hmul ds.length
    rw [Nat.mul_add, Nat.mul_one] at hn
    dsimp [k]
    omega
  have hn₂ : n ≤ (M-1)*k := by
    change n + ds.sum = M*k at hn
    have hh : k ≤ ds.sum := by dsimp [k]; omega
    have := hmul k
    omega
  let N := (n-1)/k+1
  let s := k-1-(n-1)%k
  have hd := Nat.mod_add_div (n-1) k
  have hr := Nat.mod_lt (n-1) hk
  have hN : 0 < N := Nat.succ_pos _
  have heq : n + s = N*k := by
    change n + (k-1-(n-1)%k) = ((n-1)/k+1)*k
    rw [Nat.add_mul, one_mul, Nat.mul_comm ((n-1)/k) k]
    omega
  have hN' : N < M := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_right k hh
    have hmulk := hmul k
    have hsk : s < k := by dsimp [s]; omega
    omega
  have hs : s ≤ ds.length := by dsimp [s,k]; omega
  have hb' : ∀ x ∈ bits ds.length s, x < N := by
    intro x hx
    have hx' := bits_bound hx
    by_contra! hh
    have hNx : N = 1 ∧ x = 1 := by omega
    have hz : s = 0 := by rw [hNx.1, one_mul] at heq; omega
    simp [bits, hz] at hx
    omega
  apply hm N (bits ds.length s)
  · exact ⟨hN, bits_sorted _ _, hb', by rw [bits_len hs, bits_sum]; exact heq⟩
  · exact Or.inl (by rw [bits_len hs]; omega)

lemma optimal_chain (M : ℕ) (hM : 2 < M) (ds : List ℕ) :
    ∀ j : ℕ, (-1 : ℤ)^j = 1 →
    ds.Pairwise (· ≤ ·) → (∀ x ∈ ds, x < M) → ds.sum ≤ ds.length →
    (∀ es : List ℕ, es.length = ds.length → es.sum = ds.sum →
      es.Pairwise (· ≤ ·) → (∀ x ∈ es, x < M) →
      ¬ List.Lex (· < ·) (signedRuns M j 0 es) (signedRuns M j 0 ds)) →
    List.IsChain (fun a b : ℕ => b ≤ a+2) (0 :: ds) := by
  induction ds using List.twoStepInduction with
  | nil => intros; simp
  | singleton a =>
    intro j hj hp hb hs hm
    simp at hs
    exact chain_bound [a] 0 (by simpa using (show a ≤ 2 by omega))
  | cons_cons a b t ih =>
    intro j hj hp hb hs hm
    have hj1 : (-1 : ℤ)^(j+1) = -1 := by simp [pow_succ, hj]
    have hj2 : (-1 : ℤ)^(j+1+1) = 1 := by simp [pow_succ, hj1, hj]
    have hbp := List.pairwise_cons.mp (List.pairwise_cons.mp hp).2
    have hfirst : ∀ es : List ℕ, es.length = (a::b::t).length →
        es.sum = (a::b::t).sum → es.Pairwise (· ≤ ·) →
        (∀ x ∈ es, x < M) → (∃ u, es = 0::u) → a = 0 := by
      intro es hl he hp' hb' ⟨u, hu⟩
      by_contra! ha
      apply hm es hl he hp' hb'
      subst es
      simp only [signedRuns, hj, one_mul, Nat.sub_zero]
      exact List.Lex.rel (by omega)
    let S := (a::b::t).sum
    by_cases hsmall : S ≤ t.length
    · let es := 0::0::bits t.length S
      have hl : es.length = (a::b::t).length := by simp [es, bits_len hsmall]
      have he : es.sum = (a::b::t).sum := by simp [es, bits_sum, S]
      have hp' : es.Pairwise (· ≤ ·) := by simp [es, List.pairwise_cons, bits_sorted]
      have hb' : ∀ x ∈ es, x < M := by
        intro x hx
        simp only [es, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · omega
        · omega
        · have := bits_bound hx; omega
      have ha := hfirst es hl he hp' hb' ⟨_, rfl⟩
      have hb0 : b = 0 := by
        by_contra! hh
        have hf := List.length_le_sum_of_one_le t (fun x hx => by have := hbp.1 x hx; omega)
        dsimp [S] at hsmall
        omega
      subst a
      subst b
      have hc := ih (j+1+1) hj2 hbp.2 (fun x hx => hb x (by simp [hx]))
        (by simpa [S] using hsmall)
        (by
          intro u hul hus hup hub hlex
          apply hm (0::0::u) (by simp [hul]) (by simp [hus])
            (by simp [List.pairwise_cons, hup]) (by simpa [show 0 < M by omega] using hub)
          exact List.Lex.cons (List.Lex.cons hlex))
      exact List.IsChain.cons_cons (by omega) (List.IsChain.cons_cons (by omega) hc)
    · by_cases hS : S ≤ 2
      · exact chain_bound _ 0 (fun x hx => le_trans (List.le_sum_of_mem hx) hS)
      change S ≤ t.length+2 at hs
      have ht : 0 < t.length := by omega
      have hS' : S = t.length+1 ∨ S = t.length+2 := by omega
      let u := List.replicate (t.length-1) 1 ++ [S-t.length]
      let es := 0::1::u
      have hl : es.length = (a::b::t).length := by simp [es,u]; omega
      have he : es.sum = (a::b::t).sum := by
        change es.sum = S
        simp [es,u]
        omega
      have hu : ∀ x ∈ u, 1 ≤ x ∧ x ≤ 2 := by
        intro x hx
        simp [u, List.mem_replicate] at hx
        omega
      have hp' : es.Pairwise (· ≤ ·) := by
        have hsu : 1 ≤ S-t.length := by omega
        simp [es,u,List.pairwise_cons,List.pairwise_append,List.pairwise_replicate, List.mem_replicate, hsu]
        intro x hx
        rcases hx with ⟨_,rfl⟩ | rfl <;> omega
      have hb' : ∀ x ∈ es, x < M := by
        intro x hx
        simp only [es, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · omega
        · omega
        · have := hu x hx; omega
      have ha := hfirst es hl he hp' hb' ⟨_,rfl⟩
      subst a
      have hb1 : 1 ≤ b := by
        by_contra! hh
        have : b = 0 := by omega
        subst b
        apply hm es hl he hp' hb'
        exact List.Lex.cons (List.Lex.rel (by simp [hj1]))
      have hpos := positive_bound (b::t) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb1
        · exact hb1.trans (hbp.1 x hx)) (by simpa [S] using hs)
      exact chain_bound _ 0 (by simpa using hpos)

end OMA.P_oeis_a227761

open OMA.P_oeis_a227761

theorem OMA.solution : type_of% @OMA.S_oeis_a227761.main := by
  intro n M ds hp hm
  by_cases hM : 2 < M
  · apply optimal_chain M hM ds 0 (by simp) hp.2.1 hp.2.2.1 (small_sum n M ds hp hm)
    intro es hl he hp' hb' hlex
    apply hm M es ⟨hp.1, hp', hb', by rw [hl,he]; exact hp.2.2.2⟩
    exact Or.inr ⟨by rw [hl], hlex⟩
  · exact chain_bound _ 0 (fun x hx => by have := hp.2.2.1 x hx; omega)
