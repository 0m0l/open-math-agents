import OMAReductions.R_oeis_a324296_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. At most 77 two-digit blocks survive the base and square tests.
open Finset

-- The two digit tests remove ten values each, overlapping at most once.
private lemma base_count (a : ℕ) (ha : a < 10) :
    ((range 100).filter (fun t => t % 10 ≠ a ∧ t % 11 ≠ 0)).card ≤ 81 := by
  let U := (range 10).image (fun i => a + 10*i)
  let V := (range 10).image (fun i => 11*i)
  have u10 : U.card = 10 := by
    unfold U
    rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega)]
    exact card_range 10
  have v10 : V.card = 10 := by
    unfold V
    rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega), card_range]
  have hu (t) (h : t ∈ U) : t < 100 ∧ t % 10 = a := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_range] at hi
    omega
  have hv (t) (h : t ∈ V) : t < 100 ∧ t % 11 = 0 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_range] at hi
    omega
  have hI : (U ∩ V).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨h1,h2⟩ := hu i (mem_inter.mp hi).1
    obtain ⟨h3,h4⟩ := hu j (mem_inter.mp hj).1
    have := (hv i (mem_inter.mp hi).2).2
    have := (hv j (mem_inter.mp hj).2).2
    omega
  have sub : U ∪ V ⊆ (range 100).filter (fun t => ¬ (t % 10 ≠ a ∧ t % 11 ≠ 0)) := by
    intro t ht
    simp only [mem_filter, mem_range]
    rcases mem_union.mp ht with h|h
    · have := hu t h; omega
    · have := hv t h; omega
  have h := card_le_card sub
  have := card_union_add_card_inter U V
  have hh := (range 100).card_filter_add_card_filter_not (fun t => t % 10 ≠ a ∧ t % 11 ≠ 0)
  rw [card_range] at hh
  omega

-- For odd r the five possible repeated digits of the required parity each
-- have two lifts, 50 apart. Keep one that is not divisible by 11. The five
-- representatives are distinct modulo 5, so the forbidden units digit costs at most one.
private lemma odd_hits (r c a : ℕ) (hr : ¬ 5 ∣ r) (hodd : ¬ 2 ∣ r) :
    4 ≤ ((range 100).filter (fun t => t % 10 ≠ a ∧ t % 11 ≠ 0 ∧
      (c + 2*r*t) % 100 % 11 = 0)).card := by
  have h5 : r.Coprime 5 := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hr).symm
  have h2 : r.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
  have h50 : r.Coprime 50 := h2.mul_right (h5.pow_right 2)
  have lifts (i : Fin 5) : ∃ t : ℕ, t < 100 ∧ t % 11 ≠ 0 ∧
      (c + 2*r*t) % 100 = 11*(c%2 + 2*i.val) := by
    obtain ⟨u, hu, he⟩ := Nat.exists_mul_mod_eq_of_coprime
      ((11*(c%2+2*i.val) + 100 - c%100) / 2) h50 (by decide)
    have h : (c + 2*r*u) % 100 = 11*(c%2 + 2*i.val) := by
      rw [mul_assoc]
      omega
    by_cases hz : u%11 = 0
    · refine ⟨u+50, by omega, by omega, ?_⟩
      rw [show c+2*r*(u+50) = c+2*r*u+100*r by ring, Nat.add_mul_mod_self_left, h]
    exact ⟨u,by omega,hz,h⟩
  choose f hf using lifts
  have uniq (i j : Fin 5) (h : f i % 5 = f j % 5) : i = j := by
    have q : c+2*r*f i ≡ c+2*r*f j [MOD 5] :=
      ((show f i ≡ f j [MOD 5] from h).mul_left (2*r)).add_left c
    have hi := (hf i).2.2
    have hj := (hf j).2.2
    unfold Nat.ModEq at q
    apply Fin.ext
    omega
  let S := (univ : Finset (Fin 5)).filter (fun i => f i % 10 ≠ a)
  have ex : ((univ : Finset (Fin 5)).filter (fun i => f i % 10 = a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    apply uniq
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    omega
  have hs : 4 ≤ S.card := by
    have h := (univ : Finset (Fin 5)).card_filter_add_card_filter_not (fun i => f i % 10 = a)
    rw [card_univ, Fintype.card_fin] at h
    change _ + S.card = 5 at h
    omega
  refine hs.trans (card_le_card_of_injOn f ?_ ?_)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (hf i).1, (mem_filter.mp hi).2, (hf i).2.1,
      by rw [(hf i).2.2]; omega⟩
  · intro i _ j _ eq
    exact uniq i j (congrArg (· % 5) eq)

-- At spacing 25 at most one of the four lifts is divisible by 11.
-- The forbidden units digit can remove two more, only for a matching residue modulo 5.
private lemma quad_hits (s c a b u : ℕ) (hu : u < 25)
    (he : (c+2*(2*s)*u) % 100 = 11*b) :
    (if u%5 = a%5 then 1 else 3) ≤ ((range 100).filter (fun t =>
      t%10 ≠ a ∧ t%11 ≠ 0 ∧ (c+2*(2*s)*t) % 100 = 11*b)).card := by
  let U := (range 4).filter (fun k => (u+25*k)%10 = a)
  let V := (range 4).filter (fun k => (u+25*k)%11 = 0)
  have hU : U.card ≤ 2 := by
    rw [← card_range 2]
    refine card_le_card_of_injOn (fun k => k/2) ?_ ?_
    · intro k hk
      have := mem_range.mp (mem_filter.mp hk).1
      exact mem_range.mpr (by change k/2 < 2; omega)
    · intro i hi j hj hij
      have h1 := (mem_filter.mp hi).2
      have h2 := (mem_filter.mp hj).2
      dsimp at hij
      omega
  have hV : V.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp only [V,mem_filter,mem_range] at hi hj
    omega
  let W := range 4 \ (U ∪ V)
  have hW : (if u%5 = a%5 then 1 else 3) ≤ W.card := by
    have h := card_le_card_sdiff_add_card (s := range 4) (t := U ∪ V)
    have h' := card_union_le U V
    rw [card_range] at h
    unfold W
    split
    · omega
    · have hn : U = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro k hk
        have hbad := (mem_filter.mp hk).2
        omega
      rw [hn, empty_union] at h
      rw [hn, empty_union]
      omega
  refine hW.trans (card_le_card_of_injOn (fun k => u + 25*k) ?_ ?_)
  · intro k hk
    change k ∈ W at hk
    simp only [W,mem_sdiff,mem_union,U,V,mem_filter,mem_range] at hk
    dsimp only
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega, ?_⟩
    rw [show c+2*(2*s)*(u+25*k) = c+2*(2*s)*u+100*(s*k) by ring,
      Nat.add_mul_mod_self_left, he]
  · intro i _ j _ h
    dsimp at h
    omega

-- For even r, choose two repeated digits four apart. Their two quadruples
-- are disjoint and at least one has no lift with the forbidden units digit.
private lemma even_hits (s c a : ℕ) (hr : ¬ 5 ∣ 2*s) :
    4 ≤ ((range 100).filter (fun t => t % 10 ≠ a ∧ t % 11 ≠ 0 ∧
      (c + 2*(2*s)*t) % 100 % 11 = 0)).card := by
  have hs : ¬ 5 ∣ s := by omega
  have h5 := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hs).symm
  have h25 : s.Coprime 25 := h5.pow_right 2
  let b := (3*c)%4
  have lifts (j : ℕ) (hj : j ≤ 1) : ∃ t < 25,
      (c + 2*(2*s)*t) % 100 = 11*(b + 4*j) := by
    obtain ⟨u, hu, he⟩ := Nat.exists_mul_mod_eq_of_coprime
      ((11*(b+4*j) + 100 - c%100) / 4) h25 (by decide)
    refine ⟨u,hu,?_⟩
    rw [show 2*(2*s)*u = 4*(s*u) by ring]
    unfold b at *
    omega
  obtain ⟨u,hu,he⟩ := lifts 0 (by decide)
  obtain ⟨v,hv,hf⟩ := lifts 1 (by decide)
  have diff : u%5 ≠ v%5 := by
    intro h
    have q : c+2*(2*s)*u ≡ c+2*(2*s)*v [MOD 5] :=
      ((show u ≡ v [MOD 5] from h).mul_left (2*(2*s))).add_left c
    unfold Nat.ModEq at q
    omega
  let T := fun y : ℕ => (range 100).filter (fun t =>
    t%10 ≠ a ∧ t%11 ≠ 0 ∧ (c+2*(2*s)*t) % 100 = 11*y)
  have h1 := quad_hits s c a (b + 4*0) u hu he
  have h2 := quad_hits s c a (b + 4*1) v hv hf
  have sum : 4 ≤ (T (b+4*0)).card + (T (b+4*1)).card := by
    unfold T
    split_ifs at h1 h2 <;> omega
  have hd : Disjoint (T (b+4*0)) (T (b+4*1)) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [T,mem_filter] at hx hy
    omega
  rw [← card_union_of_disjoint hd] at sum
  refine sum.trans (card_le_card ?_)
  intro x hx
  simp only [mem_union,T,mem_filter] at hx
  rcases hx with h | h <;> exact mem_filter.mpr ⟨h.1,h.2.1,h.2.2.1, by rw [h.2.2.2, Nat.mul_mod_right]⟩

theorem OMA.solution : OMA.R_oeis_a324296_R1_H2_R1.H2 := by
  intro r c a hr ha
  have hb := base_count a ha
  have hits : 4 ≤ ((range 100).filter (fun t => t%10 ≠ a ∧ t%11 ≠ 0 ∧
      (c+2*r*t)%100%11 = 0)).card := by
    by_cases h : 2 ∣ r
    · obtain ⟨s,rfl⟩ := h
      exact even_hits s c a hr
    exact odd_hits r c a hr h
  have h := ((range 100).filter (fun t => t%10 ≠ a ∧ t%11 ≠ 0)).card_filter_add_card_filter_not
    (fun t => (c+2*r*t)%100%11 = 0)
  simp only [filter_filter, and_assoc, ne_eq] at h hb hits ⊢
  omega
