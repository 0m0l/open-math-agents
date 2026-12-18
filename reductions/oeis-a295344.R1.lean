import OMAStatements.S_oeis_a295344

-- Credit: @nixhound
namespace OMA.R_oeis_a295344_R1
open OMA.S_oeis_a295344 Finset

-- A feasible set of at most three points has a bounded rational center.
-- A minimum enclosing disk is supported by a diameter or by a circumcircle.
def H1 : Prop := ∀ (n : ℕ) (t : Finset (ℤ × ℤ)), t ⊆ (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ))) →
  t.card ≤ 3 → (∃ w : ℝ × ℝ, ∀ p ∈ t,
    ((p.1:ℝ)-w.1)^2 + ((p.2:ℝ)-w.2)^2 ≤ (n:ℝ)^2) →
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 16*n^2+2 ∧
    ∃ u v : ℕ, u ≤ 2*n*d ∧ v ≤ 2*n*d ∧ ∀ p ∈ t,
      ((d:ℤ)*p.1-u)^2 + ((d:ℤ)*p.2-v)^2 ≤ ((n:ℤ)*d)^2

-- A finite integer extremum, with no free real center.
def H2 : Prop := by
  classical
  exact Set.Infinite {n : ℕ |
    let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
    let A (t : Finset (ℤ × ℤ)) : Prop := ∃ d : ℕ, 1 ≤ d ∧ d ≤ 16*n^2+2 ∧
        ∃ u v : ℕ, u ≤ 2*n*d ∧ v ≤ 2*n*d ∧ ∀ p ∈ t,
          ((d:ℤ)*p.1-u)^2 + ((d:ℤ)*p.2-v)^2 ≤ ((n:ℤ)*d)^2
    4 ∣ (B.powerset.filter (fun s => ∀ t ∈ s.powerset, t.card ≤ 3 → A t)).sup card}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295344.main := by
  classical
  intro hc hInf
  let inside (n : ℕ) (c : ℝ × ℝ) (p : ℤ × ℤ) : Prop :=
    ((p.1:ℝ)-c.1)^2 + ((p.2:ℝ)-c.2)^2 ≤ (n:ℝ)^2
  let box (n : ℕ) : Finset (ℤ × ℤ) :=
    (Icc 0 (2*(n:ℤ))).product (Icc 0 (2*(n:ℤ)))

  have axis {u v : ℝ} {a : ℤ} {n : ℕ}
      (h : ((a:ℝ)-u)^2+v^2 ≤ (n:ℝ)^2) :
      a - ⌈u-n⌉ ∈ Icc (0:ℤ) (2*(n:ℤ)) := by
    have h₁ : u-n ≤ (a:ℝ) := by
      by_contra! hh
      nlinarith [sq_nonneg v, mul_self_lt_mul_self (show (0:ℝ) ≤ n by positivity)
        (show (n:ℝ) < u-a by linarith)]
    have h₂ : (a:ℝ) ≤ u+n := by
      by_contra! hh
      nlinarith [sq_nonneg v, mul_self_lt_mul_self (show (0:ℝ) ≤ n by positivity)
        (show (n:ℝ) < a-u by linarith)]
    have hlo := Int.ceil_le.mpr h₁
    have hhi : (a:ℝ) ≤ ⌈u-n⌉ + 2*(n:ℝ) := by linarith [Int.le_ceil (u-n)]
    have hhi' : a ≤ ⌈u-n⌉ + 2*(n:ℤ) := by exact_mod_cast hhi
    simp only [mem_Icc]
    omega

  have normal (n : ℕ) (c : ℝ × ℝ) :
      ∃ (s : Finset (ℤ × ℤ)) (w : ℝ × ℝ), s ⊆ box n ∧
        (∀ p ∈ s, inside n w p) ∧ s.card = pointCount n c.1 c.2 ∧
        {p | inside n c p}.Finite := by
    classical
    let a := ⌈c.1-n⌉
    let b := ⌈c.2-n⌉
    let w : ℝ × ℝ := (c.1-a,c.2-b)
    let s := (box n).filter (inside n w)
    let shift (p : ℤ × ℤ) : ℤ × ℤ := (p.1+a,p.2+b)
    have he (p : ℤ × ℤ) : inside n c (shift p) ↔ inside n w p := by
      simp only [inside,shift,w, Int.cast_add]
      ring_nf
    have hset : {p | inside n c p} = shift '' (↑s : Set _) := by
      ext p
      constructor
      · intro hp
        change ((p.1:ℝ)-c.1)^2+((p.2:ℝ)-c.2)^2 ≤ (n:ℝ)^2 at hp
        let q : ℤ × ℤ := (p.1-a,p.2-b)
        have hq : shift q = p := by simp [shift,q]
        refine ⟨q,mem_filter.mpr ⟨mem_product.mpr ⟨axis hp,axis (v := (p.1:ℝ)-c.1) (by linarith only [hp])⟩,
          (he q).mp (hq ▸ hp)⟩,hq⟩
      · rintro ⟨q,hq,rfl⟩
        exact (he q).mpr (mem_filter.mp hq).2
    have hinj : Function.Injective shift := by
      rintro ⟨x,y⟩ ⟨u,v⟩ hh
      simpa [shift] using hh
    refine ⟨s,w,filter_subset ..,fun p hp => (mem_filter.mp hp).2,?_,?_⟩
    · change s.card = {p | inside n c p}.ncard
      rw [hset,Set.ncard_image_of_injective _ hinj,Set.ncard_coe_finset]
    · rw [hset]
      exact s.finite_toSet.image _

  have helly (n : ℕ) (s : Finset (ℤ × ℤ))
      (h : ∀ t ⊆ s, t.card ≤ 3 → ∃ w, ∀ p ∈ t, inside n w p) :
      ∃ w, ∀ p ∈ s, inside n w p := by
    let pt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(p.1:ℝ),(p.2:ℝ)]
    let F (p : ℤ × ℤ) := Metric.closedBall (pt p) (n:ℝ)
    have he (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
        x ∈ F p ↔ inside n (x 0,x 1) p := by
      change dist x (pt p) ≤ (n:ℝ) ↔ _
      rw [← sq_le_sq₀ dist_nonneg (Nat.cast_nonneg n),EuclideanSpace.dist_sq_eq]
      simp [inside,Fin.sum_univ_two,pt,Real.dist_eq,sq_abs,sub_sq_comm]
    obtain ⟨x,hx⟩ := Convex.helly_theorem' (F := F) (s := s)
      (fun p _ => convex_closedBall (pt p) (n:ℝ)) (fun t ht hcard => by
        obtain ⟨w,hw⟩ := h t ht (by simpa using hcard)
        let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w.1,w.2]
        exact ⟨x,Set.mem_iInter₂.mpr fun p hp => (he x p).mpr (by simpa [x] using hw p hp)⟩)
    exact ⟨_, fun p hp => (he x p).mp (Set.mem_iInter₂.mp hx p hp)⟩

  have combinatorial (n : ℕ) (A : Finset (ℤ × ℤ) → Prop) [DecidablePred A]
      (hforward : ∀ t ⊆ box n, t.card ≤ 3 → (∃ w, ∀ p ∈ t, inside n w p) → A t)
      (hback : ∀ t ⊆ box n, t.card ≤ 3 → A t → ∃ w, ∀ p ∈ t, inside n w p) :
      maximumCount n = ((box n).powerset.filter (fun s =>
        ∀ t ∈ s.powerset, t.card ≤ 3 → A t)).sup card := by
    classical
    let B := box n
    let fam := B.powerset.filter (fun s => ∀ t ∈ s.powerset, t.card ≤ 3 → A t)
    change sSup (Set.range fun c : ℝ × ℝ => pointCount n c.1 c.2) = fam.sup card
    have up (c : ℝ × ℝ) : pointCount n c.1 c.2 ≤ fam.sup card := by
      obtain ⟨s,w,hs,hw,hc,_⟩ := normal n c
      rw [← hc]
      apply Finset.le_sup (f := card)
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr hs,fun t ht ht3 => ?_⟩
      have hts := mem_powerset.mp ht
      exact hforward t (hts.trans hs) ht3 ⟨w,fun p hp => hw p (hts hp)⟩
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr up)
    · apply Finset.sup_le
      intro s hs
      obtain ⟨hb,ha⟩ := mem_filter.mp hs
      have hsB := mem_powerset.mp hb
      obtain ⟨w,hw⟩ := helly n s fun t ht ht3 =>
        hback t (ht.trans hsB) ht3 (ha t (mem_powerset.mpr ht) ht3)
      have hfin := normal n w
      obtain ⟨_,_,_,_,_,hf⟩ := hfin
      have hcard : s.card ≤ pointCount n w.1 w.2 := by
        change s.card ≤ {p | inside n w p}.ncard
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun p hp => hw p hp) hf
      exact hcard.trans (le_csSup ⟨_,Set.forall_mem_range.mpr up⟩ ⟨w,rfl⟩)


  apply hInf.mono
  intro n hn
  let A (t : Finset (ℤ × ℤ)) : Prop := ∃ d : ℕ, 1 ≤ d ∧ d ≤ 16*n^2+2 ∧
      ∃ u v : ℕ, u ≤ 2*n*d ∧ v ≤ 2*n*d ∧ ∀ p ∈ t,
        ((d:ℤ)*p.1-u)^2 + ((d:ℤ)*p.2-v)^2 ≤ ((n:ℤ)*d)^2
  change 4 ∣ maximumCount n
  rw [combinatorial n A (hc n) ?_]
  · exact hn
  intro t _ _ ha
  obtain ⟨d,hd,_,u,v,_,_,hp⟩ := ha
  refine ⟨((u:ℝ)/d,(v:ℝ)/d),fun p hin => ?_⟩
  have hh := hp p hin
  have hr : ((d:ℝ)*p.1-u)^2 + ((d:ℝ)*p.2-v)^2 ≤ ((n:ℝ)*d)^2 := by
    exact_mod_cast hh
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  change ((p.1:ℝ)-u/d)^2 + ((p.2:ℝ)-v/d)^2 ≤ (n:ℝ)^2
  field_simp
  nlinarith only [hr]

end OMA.R_oeis_a295344_R1
