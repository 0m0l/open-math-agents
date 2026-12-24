import OMAStatements.S_oeis_a327421

/-!
# Kolakoski chain convergence and exact first disagreements

The pointwise conjecture and the generation-length formula are proved below.
The latter was suggested on OEIS A327421 by Andrei Zabolotskii.
Jean-Christophe Hervé recorded the generation recurrence on A054352.
Credit: @jh005479-sudo.
-/

namespace ParallelA327421

open OMA.S_oeis_a327421 Filter
open scoped BigOperators

theorem kolakoski_facts :
    let total (r : ℕ → ℕ) (t : ℕ) : ℕ := ∑ j ∈ Finset.range t, r j
    let _Binary (r : ℕ → ℕ) : Prop := ∀ j, r j = 1 ∨ r j = 2
    let _First (r s : ℕ → ℕ) (d : ℕ) : Prop := (∀ j < d, r j = s j) ∧ r d ≠ s d
    let cuts (K : ℕ → ℕ) : ℕ → ℕ :=
      Nat.rec 0 (fun _ t => total K t + 1)
    let oddWeight (K : ℕ → ℕ) (t : ℕ) : ℕ :=
      ∑ i ∈ Finset.range t, if Even i then 0 else K i
    let imbalance (K : ℕ → ℕ) (t : ℕ) : ℝ :=
      ((2:ℝ)*oddWeight K t - total K t)/(total K t+2)
    (∃ S : ℕ → ℕ → ℕ → ℕ, ∀ n, 2 ≤ n → IsChain n (S n)) ∧
    (∃ K : ℕ → ℕ, K = expand 1 K) ∧
    (∀ (S : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ), (∀ n, 2 ≤ n → IsChain n (S n)) → K = expand 1 K →
      ∀ j, ∀ n ≥ j+2, S n n j = K j ∧ S n 1 j = 3 - K j) ∧
    (∀ (S : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ), (∀ n, 2 ≤ n → IsChain n (S n)) → K = expand 1 K →
      ∀ m, a S (m+2) = cuts K m + 1) ∧
    (∀ K : ℕ → ℕ, K = expand 1 K →
      ∀ t, total K (total K t) = total K t + oddWeight K t) ∧
    ((type_of% @OMA.S_oeis_a327421.main) ↔
      ∀ K : ℕ → ℕ, K = expand 1 K →
      Tendsto (fun m : ℕ => imbalance K (cuts K m)) atTop (nhds 0)) := by
  intro total Binary First cuts oddWeight imbalance
  have sum_succ (r : ℕ → ℕ) (t : ℕ) : total r (t+1) = total r t + r t := by
    simp [total, Finset.sum_range_succ]

  have sum_strict {r : ℕ → ℕ} (hr : Binary r) : StrictMono (total r) := by
    apply strictMono_nat_of_lt_succ
    intro t
    have ht := hr t
    rw [sum_succ]
    omega

  have sum_agree {r s : ℕ → ℕ} {d t : ℕ} (h : ∀ j < d, r j = s j) (ht : t ≤ d) :
      total r t = total s t := by
    apply Finset.sum_congr rfl
    intro j hj
    exact h j (lt_of_lt_of_le (Finset.mem_range.mp hj) ht)

  have letters {c : ℕ} (hc : c=1 ∨ c=2) (r : ℕ → ℕ) : Binary (expand c r) := by
    intro j
    unfold expand
    split <;> omega

  have at_run {r : ℕ → ℕ} (hr : Binary r) (c t x : ℕ)
      (lo : total r t ≤ x) (hi : x < total r (t+1)) :
      expand c r x = if Even t then c else 3-c := by
    have hm := sum_strict hr
    have ht : t ≤ x := (hm.id_le t).trans lo
    have he : ((Finset.range (x+1)).filter (fun j => total r (j+1) ≤ x)) = Finset.range t := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      constructor
      · rintro ⟨_,hj⟩
        by_contra! hn
        have hh : total r (t+1) ≤ total r (j+1) := hm.monotone (by omega)
        omega
      · intro hj
        exact ⟨by omega,(hm.monotone (by omega : j+1≤t)).trans lo⟩
    have hcard := congrArg Finset.card he
    rw [Finset.card_range] at hcard
    exact congrArg (fun m : ℕ => if Even m then c else 3-c) hcard

  have first_letter {r : ℕ → ℕ} (hr : Binary r) (c : ℕ) : expand c r 0 = c := by
    have h := hr 0
    have he := at_run hr c 0 0 (by simp [total]) (by simp [total]; omega)
    simpa using he

  have prefix_expands {r s : ℕ → ℕ} {d : ℕ} (hr : Binary r) (hs : Binary s)
      (h : ∀ j < d, r j = s j) (c : ℕ) :
      ∀ x < total s d + 1, expand c r x = expand c s x := by
    intro x hx
    have same := sum_agree h (le_refl d)
    have he : ((Finset.range (x+1)).filter (fun j => total r (j+1) ≤ x)) =
        ((Finset.range (x+1)).filter (fun j => total s (j+1) ≤ x)) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      by_cases hj : j+1 ≤ d
      · rw [sum_agree h hj]
      · have h1 := sum_strict hr (by omega : d < j+1)
        have h2 := sum_strict hs (by omega : d < j+1)
        omega
    exact congrArg (fun m : ℕ => if Even m then c else 3-c) (congrArg Finset.card he)

  have diff_expands {r s : ℕ → ℕ} {d : ℕ} (hr : Binary r) (hs : Binary s)
      (h : First r s d) : First (expand 1 r) (expand 1 s) (total s d + 1) := by
    refine ⟨prefix_expands hr hs h.1 1, ?_⟩
    have eq := sum_agree h.1 (le_refl d)
    have hr' := hr d
    have hs' := hs d
    have ne := h.2
    have rsmall (hsml : r d=1) (hbig : s d=2) :
        expand 1 r (total s d+1) ≠ expand 1 s (total s d+1) := by
      have hn := hr (d+1)
      have h0 := at_run hr 1 (d+1) (total s d+1) (by rw [sum_succ,eq,hsml]) (by
        rw [sum_succ, sum_succ r d,eq,hsml]; omega)
      have h1 := at_run hs 1 d (total s d+1) (by omega) (by rw [sum_succ,hbig]; omega)
      rw [h0,h1]
      simp [Nat.even_add_one]
      split <;> simp_all
    rcases (by omega : r d=1 ∧ s d=2 ∨ r d=2 ∧ s d=1) with ⟨a,b⟩ | ⟨a,b⟩
    · exact rsmall a b
    · have hn := hs (d+1)
      have h0 := at_run hs 1 (d+1) (total s d+1) (by rw [sum_succ,b]) (by
        rw [sum_succ, sum_succ s d,b]; omega)
      have h1 := at_run hr 1 d (total s d+1) (by omega) (by rw [sum_succ,a,eq]; omega)
      rw [h0,h1]
      simp [Nat.even_add_one]
      split <;> simp_all

  have cut_grows (K : ℕ → ℕ) (hk : Binary K) (m : ℕ) :
      cuts K m < cuts K (m+1) := by
    change cuts K m < total K (cuts K m) + 1
    have hh : cuts K m ≤ total K (cuts K m) := (sum_strict hk).id_le _
    omega

  have chain_binary {n : ℕ} {s : ℕ → ℕ → ℕ} (hc : IsChain n s)
      {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) : Binary (s i) := by
    by_cases first : i = 1
    · subst i; rw [hc.1]; exact letters (by decide) _
    · rw [hc.2 i (by omega) hin]
      exact letters (by decide) _

  have row_first {n : ℕ} {s : ℕ → ℕ → ℕ} {K : ℕ → ℕ}
      (_hn : 2 ≤ n) (hc : IsChain n s) (hk : K = expand 1 K)
      (i : ℕ) (hi : i+1 ≤ n) : First (s (i+1)) K (cuts K i) := by
    have hK : Binary K := hk ▸ letters (by decide) K
    induction i with
    | zero =>
      have hsn := chain_binary hc (by omega : 1≤n) le_rfl
      have es : s 1 0 = 2 := by rw [hc.1,first_letter hsn]
      have ek : K 0 = 1 := (congrFun hk 0).trans (first_letter hK _)
      change First (s 1) K 0
      exact ⟨by intro j hj; omega, by omega⟩
    | succ i ih =>
      have hr : Binary (s (i+1)) := chain_binary hc (by omega) (by omega)
      have htransfer := diff_expands hr hK (ih (by omega))
      have he : s (i+1+1) = expand 1 (s (i+1)) := by
        simpa using hc.2 (i+1+1) (by omega) hi
      rw [he]
      change First (expand 1 (s (i+1))) K (total K (cuts K i)+1)
      simpa only [← hk] using htransfer

  have chain_cut {S : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
      (hc : ∀ n, 2 ≤ n → IsChain n (S n)) (hk : K = expand 1 K) (m : ℕ) :
      a S (m+2) = cuts K m + 1 := by
    let n := m+2
    have hn : 2≤n := by dsimp [n]; omega
    let s := S n
    have hch : IsChain n s := hc n hn
    have hb : Binary K := hk ▸ letters (by decide) K
    have lo := row_first hn hch hk m (by dsimp [n]; omega)
    have hi := row_first hn hch hk (m+1) (le_refl _)
    have hg := cut_grows K hb m
    have he1 : n-1=m+1 := rfl
    have he2 : n=m+1+1 := rfl
    let D := {i : ℕ | S n (n-1) i ≠ S n n i}
    have hm : cuts K m ∈ D := by
      change s (n-1) _ ≠ s n _
      rw [he1,he2,hi.1 _ hg]
      exact lo.2
    have he : sInf D = cuts K m := by
      apply le_antisymm (Nat.sInf_le hm)
      apply le_csInf ⟨_,hm⟩
      intro j hj
      by_contra! hj'
      have e1 := lo.1 j hj'
      have e2 := hi.1 j (lt_trans hj' hg)
      apply hj
      change s (n-1) j = s n j
      rw [he1,he2,e1,e2]
    change a S n = _
    simp only [a, Nat.not_lt.mpr hn, ↓reduceIte]
    exact congrArg (·+1) he

  have endpoints {S : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
      (hc : ∀ n, 2 ≤ n → IsChain n (S n)) (hk : K = expand 1 K) :
      ∀ j, ∀ n ≥ j+2, S n n j = K j ∧ S n 1 j = 3 - K j := by
    intro j n hn
    have hK : Binary K := hk ▸ letters (by decide) K
    have hcut : StrictMono (cuts K) := strictMono_nat_of_lt_succ (cut_grows K hK)
    have h2 : 2 ≤ n := by omega
    have hch := hc n h2
    obtain ⟨i, rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
    have hrow := row_first h2 hch hk i (le_refl _)
    have hlen : i ≤ cuts K i := hcut.id_le _
    have hp := hrow.1 j (by omega)
    refine ⟨hp, ?_⟩
    have hr := chain_binary hch (by omega : 1 ≤ i+1) (le_refl _)
    have hpartial := prefix_expands hr hK hrow.1 1
    have hlen' : cuts K i ≤ total K (cuts K i) := (sum_strict hK).id_le _
    have eq := hpartial j (by omega)
    rw [← hk] at eq
    have comp (r : ℕ → ℕ) : expand 2 r j = 3-expand 1 r j := by
      unfold expand
      split <;> decide
    rw [hch.1, comp, eq]

  have complete_runs {K : ℕ → ℕ} (hk : K = expand 1 K) (t : ℕ) :
      total K (total K t) = total K t + oddWeight K t := by
    have hb : Binary K := hk ▸ letters (by decide) K
    induction t with
    | zero => simp [total,oddWeight]
    | succ t ih =>
      let s := total K t
      have first := (congrFun hk s).trans (at_run hb 1 t s le_rfl (by
        change total K t < total K (t+1)
        exact sum_strict hb (by omega)))
      have weight : oddWeight K (t+1) = oddWeight K t + (if Even t then 0 else K t) := by
        simp [oddWeight,Finset.sum_range_succ]
      rcases hb t with h1 | h2
      · rw [sum_succ K t,h1,sum_succ,ih,weight]
        change _ + K s = _
        rw [first]
        by_cases he : Even t <;> simp [he, h1] <;> omega
      · have second := (congrFun hk (s+1)).trans (at_run hb 1 t (s+1) (by dsimp [s]; omega) (by
          rw [sum_succ,h2]; dsimp [s]; omega))
        rw [sum_succ K t,h2,show total K t+2=total K t+1+1 by rfl,sum_succ,sum_succ,ih,weight]
        change _ + K s + K (s+1) = _
        rw [first,second]
        by_cases he : Even t <;> simp [he, h2] <;> omega

  have corrected_growth {K : ℕ → ℕ} (hk : K = expand 1 K) (m : ℕ) :
      ((cuts K (m+2) + 1 : ℕ) : ℝ) / (cuts K (m+1) + 1) =
      3/2 + imbalance K (cuts K m)/2 +
        (K (total K (cuts K m)) - 1 : ℝ) / (total K (cuts K m) + 2) := by
    let t := cuts K m
    change (((total K (total K t + 1) + 1 + 1 : ℕ) : ℝ) / (↑(total K t + 1) + 1)) = _
    change _ = 3/2 + imbalance K t / 2 + _
    rw [sum_succ,complete_runs hk]
    simp only [Nat.cast_add,Nat.cast_one,imbalance]
    change _ = 3/2 + _ + ((K (total K t) : ℝ)-1)/(total K t+2)
    have hn : (total K t : ℝ)+2 ≠ 0 := by positivity
    have hm : (total K t : ℝ)+1+1 = (total K t : ℝ)+2 := by ring
    rw [hm]
    field_simp
    ring

  have correction_zero {K : ℕ → ℕ} (hk : K = expand 1 K) :
      Tendsto (fun m : ℕ => (K (total K (cuts K m)) - 1 : ℝ)/(total K (cuts K m)+2)) atTop (nhds 0) := by
    have hb : Binary K := hk ▸ letters (by decide) K
    have hcm : StrictMono (cuts K) := strictMono_nat_of_lt_succ (cut_grows K hb)
    have htop : Tendsto (fun m => total K (cuts K m)+1) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_id
      intro m
      have e : m ≤ cuts K m := hcm.id_le _
      have f : cuts K m ≤ total K (cuts K m) := (sum_strict hb).id_le _
      exact Nat.le_trans (e.trans f) (Nat.le_succ _)
    have hbound : Tendsto (fun m : ℕ => (1:ℝ)/(total K (cuts K m)+2)) atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp htop
      convert h using 1
      ext m
      simp; ring
    apply squeeze_zero _ _ hbound
    · intro m
      have h := hb (total K (cuts K m))
      rcases h with h | h
      all_goals rw [h]; norm_num
      all_goals positivity
    · intro m
      have h := hb (total K (cuts K m))
      rcases h with h | h
      all_goals rw [h]; norm_num
      all_goals positivity

  have ratio_iff {S : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
      (hc : ∀ n, 2 ≤ n → IsChain n (S n)) (hk : K = expand 1 K) :
      Tendsto (fun i : ℕ => (a S i : ℝ)/a S (i+1)) atTop (nhds (2/3)) ↔
      Tendsto (fun m : ℕ => imbalance K (cuts K m)) atTop (nhds 0) := by
    let g (m : ℕ) := ((cuts K (m+2) + 1 : ℕ) : ℝ)/(cuts K (m+1)+1)
    let e (m : ℕ) := (K (total K (cuts K m)) - 1 : ℝ)/(total K (cuts K m)+2)
    have he : Tendsto e atTop (nhds 0) := correction_zero hk
    have hterms (m : ℕ) : (a S (m+3) : ℝ)/a S (m+3+1) = (g m)⁻¹ := by
      rw [show m+3=m+1+2 by omega,show m+1+2+1=m+2+2 by omega,
        chain_cut hc hk (m+1),chain_cut hc hk (m+2)]
      simp [g]
    have reciprocal : Tendsto (fun i : ℕ => (a S i : ℝ)/a S (i+1)) atTop (nhds (2/3)) ↔
        Tendsto g atTop (nhds (3/2)) := by
      rw [← tendsto_add_atTop_iff_nat 3]
      change Tendsto (fun m : ℕ => (a S (m+3) : ℝ)/a S (m+3+1)) atTop (nhds (2/3)) ↔ _
      simp_rw [hterms]
      constructor
      · intro h
        have hh := h.inv₀ (by norm_num : (2/3 : ℝ) ≠ 0)
        convert hh using 1 <;> simp
      · intro h
        have hh := h.inv₀ (by norm_num : (3/2 : ℝ) ≠ 0)
        convert hh using 1
        norm_num
    rw [reciprocal]
    have eq (m : ℕ) : g m = 3/2 + imbalance K (cuts K m)/2 + e m := corrected_growth hk m
    constructor
    · intro hg
      have hh := ((hg.sub (tendsto_const_nhds (x := (3/2:ℝ)))).sub he).mul_const 2
      have v : ((3/2 : ℝ)-3/2-0)*2 = 0 := by ring
      rw [v] at hh
      apply hh.congr'
      filter_upwards with m
      rw [eq]; ring
    · intro hi
      have hh := ((tendsto_const_nhds (x := (3/2:ℝ))).add (hi.div_const 2)).add he
      have v : (3/2:ℝ)+0/2+0=3/2 := by ring
      rw [v] at hh
      apply hh.congr'
      filter_upwards with m
      exact (eq m).symm

  have fixed_rows (color prev : ℕ → ℕ) (hcol : ∀ i, color i=1 ∨ color i=2) :
      ∃ s : ℕ → ℕ → ℕ, ∀ i, s i = expand (color i) (s (prev i)) := by
    let stage : ℕ → ℕ → ℕ → ℕ := Nat.rec (fun _ _ => 1)
      (fun _ rows i => expand (color i) (rows (prev i)))
    have eq_stage (m i : ℕ) : stage (m+1) i = expand (color i) (stage m (prev i)) := rfl
    have bin (m i : ℕ) : Binary (stage m i) := by
      cases m with
      | zero => intro j; exact Or.inl rfl
      | succ m => rw [eq_stage]; exact letters (hcol i) _
    have consecutive (m : ℕ) : ∀ i j, j < m → stage m i j = stage (m+1) i j := by
      induction m with
      | zero => intro i j hj; omega
      | succ m ih =>
        intro i j hj
        have ht : m ≤ total (stage (m+1) (prev i)) m := (sum_strict (bin (m+1) (prev i))).id_le m
        exact prefix_expands (bin m _) (bin (m+1) _) (ih (prev i)) (color i) j (by omega)
    have stable (i j m : ℕ) (hjm : j+1 ≤ m) : stage (j+1) i j = stage m i j := by
      induction m, hjm using Nat.le_induction with
      | base => rfl
      | succ m hm ih => exact ih.trans (consecutive m i j (by omega))
    let s (i j : ℕ) := stage (j+1) i j
    have bs (i : ℕ) : Binary (s i) := fun j => bin (j+1) i j
    refine ⟨s, ?_⟩
    intro i
    funext j
    have agree (q : ℕ) (hq : q < j) : stage j (prev i) q = s (prev i) q := (stable _ _ _ (by omega)).symm
    have ht : j ≤ total (s (prev i)) j := (sum_strict (bs _)).id_le _
    exact prefix_expands (bin j _) (bs _) agree (color i) j (by omega)

  have chains_exist : ∃ S : ℕ → ℕ → ℕ → ℕ, ∀ n, 2 ≤ n → IsChain n (S n) := by
    classical
    have exists_rows (n : ℕ) : ∃ s : ℕ → ℕ → ℕ, IsChain n s := by
      let color (i : ℕ) := if i=1 then 2 else 1
      let prev (i : ℕ) := if i=1 then n else i-1
      have hcolor (i : ℕ) : color i=1 ∨ color i=2 := by dsimp [color]; split <;> omega
      obtain ⟨s,hs⟩ := fixed_rows color prev hcolor
      refine ⟨s, ?_, ?_⟩
      · simpa [color,prev] using hs 1
      · intro i hi _
        have h : i ≠ 1 := by omega
        simpa [color,prev,h] using hs i
    exact ⟨fun n => (exists_rows n).choose, fun n _ => (exists_rows n).choose_spec⟩

  have fixed_word_exists : ∃ K : ℕ → ℕ, K = expand 1 K := by
    obtain ⟨s,hs⟩ := fixed_rows (fun _ => 1) id (fun _ => Or.inl rfl)
    exact ⟨s 0,hs 0⟩

  have parity_criterion :
      (type_of% @OMA.S_oeis_a327421.main) ↔
        ∀ K : ℕ → ℕ, K = expand 1 K →
          Tendsto (fun m : ℕ => imbalance K (cuts K m)) atTop (nhds 0) := by
    constructor
    · intro h K hk
      obtain ⟨S,hS⟩ := chains_exist
      exact (ratio_iff hS hk).mp (h S hS K hk).2
    · intro h S hS K hk
      constructor
      · intro j
        filter_upwards [eventually_ge_atTop (j+2)] with n hn
        exact endpoints hS hk j n hn
      · exact (ratio_iff hS hk).mpr (h K hk)
  exact ⟨chains_exist, fixed_word_exists, fun S K hS hK => @endpoints S K hS hK, fun S K hS hK => @chain_cut S K hS hK, fun K hk => @complete_runs K hk, parity_criterion⟩

theorem chain_family_exists :
    ∃ S : ℕ → ℕ → ℕ → ℕ, ∀ n, 2 ≤ n → IsChain n (S n) :=
  kolakoski_facts.1

theorem word_exists :
    ∃ K : ℕ → ℕ, K = expand 1 K :=
  kolakoski_facts.2.1

theorem pointwise_endpoints :
    ∀ (S : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ), (∀ n, 2 ≤ n → IsChain n (S n)) → K = expand 1 K →
      ∀ j, ∀ n ≥ j+2, S n n j = K j ∧ S n 1 j = 3 - K j :=
  kolakoski_facts.2.2.1

theorem first_disagreement_formula :
    ∀ (S : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ), (∀ n, 2 ≤ n → IsChain n (S n)) → K = expand 1 K →
      let runSum (t : ℕ) := ∑ i ∈ Finset.range t, K i
      let D : ℕ → ℕ := Nat.rec 0 (fun _ t => runSum t + 1)
      ∀ m, a S (m+2) = D m + 1 :=
  kolakoski_facts.2.2.2.1

theorem weighted_run_sum :
    ∀ K : ℕ → ℕ, K = expand 1 K →
      let runSum (t : ℕ) := ∑ i ∈ Finset.range t, K i
      let marked (t : ℕ) := ∑ i ∈ Finset.range t, if Even i then 0 else K i
      ∀ t, runSum (runSum t) = runSum t + marked t :=
  kolakoski_facts.2.2.2.2.1

theorem parity_equivalence :
    (type_of% @OMA.S_oeis_a327421.main) ↔
      ∀ K : ℕ → ℕ, K = expand 1 K →
      let runSum (t : ℕ) := ∑ i ∈ Finset.range t, K i
      let D : ℕ → ℕ := Nat.rec 0 (fun _ t => runSum t + 1)
      let marked (t : ℕ) := ∑ i ∈ Finset.range t, if Even i then 0 else K i
      Tendsto (fun m : ℕ => ((2 : ℝ)*marked (D m) - runSum (D m))/(runSum (D m)+2)) atTop (nhds 0) :=
  kolakoski_facts.2.2.2.2.2

end ParallelA327421

namespace OMA.R_oeis_a327421_R1

open OMA.S_oeis_a327421 Filter ParallelA327421
open scoped BigOperators

/-- Upper bound on the excess contribution of odd-numbered runs. -/
def H1 : Prop :=
  ∀ K : ℕ → ℕ, K = expand 1 K →
      let runSum (t : ℕ) := ∑ i ∈ Finset.range t, K i
      let D : ℕ → ℕ := Nat.rec 0 (fun _ t => runSum t + 1)
      let marked (t : ℕ) := ∑ i ∈ Finset.range t, if Even i then 0 else K i
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ((2 : ℝ)*marked (D m) - runSum (D m))/(runSum (D m)+2) < ε

/-- Lower bound on the same signed excess along all generation cutoffs. -/
def H2 : Prop :=
  ∀ K : ℕ → ℕ, K = expand 1 K →
      let runSum (t : ℕ) := ∑ i ∈ Finset.range t, K i
      let D : ℕ → ℕ := Nat.rec 0 (fun _ t => runSum t + 1)
      let marked (t : ℕ) := ∑ i ∈ Finset.range t, if Even i then 0 else K i
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ((2 : ℝ)*marked (D m) - runSum (D m))/(runSum (D m)+2) > -ε

theorem necessary (h : type_of% @OMA.S_oeis_a327421.main) : H1 ∧ H2 := by
  constructor
  · intro K hk runSum D marked ε hε
    exact (tendsto_order.mp (parity_equivalence.mp h K hk)).2 ε hε
  · intro K hk runSum D marked ε hε
    exact (tendsto_order.mp (parity_equivalence.mp h K hk)).1 (-ε) (by linarith)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327421.main := by
  intro upper lower
  apply parity_equivalence.mpr
  intro K hk
  apply tendsto_order.mpr
  constructor
  · intro a ha
    simpa only [neg_neg] using lower K hk (-a) (by linarith)
  · exact upper K hk

end OMA.R_oeis_a327421_R1
