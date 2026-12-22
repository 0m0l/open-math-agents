import OMAReductions.R_Erdos78_erdos_78_R1

namespace OMA.R_Erdos78_erdos_78_R1_H1_R1

open Filter ComplexityTheory Erdos78

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ a : List Bool × ℕ × ℕ → Bool, IsPolyTime a ∧
    ∀ᶠ j : ℕ in atTop, NoHomogeneousSet (explicitGraph a (2 ^ j)) ⌈c * (j : ℝ)⌉₊

def H2 : Prop :=
  ∀ (a : List Bool × ℕ × ℕ → Bool)
    (f : Fin 4 → Fin 4 → Bool → Bool → Bool), IsPolyTime a →
    IsPolyTime (fun x : List Bool × ℕ × ℕ =>
      let s := List.replicate (x.1.length / 4) true
      let u := x.2.1 / 4
      let v := x.2.2 / 4
      f ⟨x.2.1 % 4, Nat.mod_lt _ (by decide)⟩
        ⟨x.2.2 % 4, Nat.mod_lt _ (by decide)⟩
        (a (s, u, v)) (a (s, v, u)))

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R1.H1 := by
  classical
  rintro ⟨c, hc, a, ha, hev⟩ hpoly
  let path : Fin 4 → Fin 4 → Bool := fun i j =>
    decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  let f : Fin 4 → Fin 4 → Bool → Bool → Bool := fun i j p q =>
    if i = j then
      if i = 0 ∨ i = 3 then p || q else !(p || q)
    else path i j
  let b : List Bool × ℕ × ℕ → Bool := fun x =>
    let s := List.replicate (x.1.length / 4) true
    let u := x.2.1 / 4
    let v := x.2.2 / 4
    f ⟨x.2.1 % 4, Nat.mod_lt _ (by decide)⟩
      ⟨x.2.2 % 4, Nat.mod_lt _ (by decide)⟩
      (a (s, u, v)) (a (s, v, u))
  refine ⟨2 * c + 1, by positivity, b, hpoly a f ha, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨K + 2, fun k hk₀ => ?_⟩
  let j := k - 2
  have hk : k = 2 + j := by dsimp [j]; omega
  have hj : K ≤ j := by dsimp [j]; omega
  let n := 2 ^ j
  let m := ⌈c * (j : ℝ)⌉₊
  let G := explicitGraph a n
  let F := explicitGraph b (4 * n)
  have hG : NoHomogeneousSet G m := hK j hj

  let e : (Fin 4 × Fin n) ≃ Fin (4 * n) :=
    { toFun := fun p => ⟨4 * (p.2 : ℕ) + (p.1 : ℕ), by
        have hi := p.1.isLt
        have hx := p.2.isLt
        omega⟩
      invFun := fun v => (⟨(v : ℕ) % 4, by omega⟩, ⟨(v : ℕ) / 4, by
        have hv := v.isLt
        omega⟩)
      left_inv := by
        rintro ⟨i, x⟩
        have hi := i.isLt
        apply Prod.ext
        · apply Fin.ext
          change (4 * (x : ℕ) + (i : ℕ)) % 4 = (i : ℕ)
          omega
        · apply Fin.ext
          change (4 * (x : ℕ) + (i : ℕ)) / 4 = (x : ℕ)
          omega
      right_inv := by
        intro v
        apply Fin.ext
        change 4 * ((v : ℕ) / 4) + (v : ℕ) % 4 = (v : ℕ)
        omega }
  have hcoord (p : Fin 4 × Fin n) :
      (e p : ℕ) % 4 = (p.1 : ℕ) ∧ (e p : ℕ) / 4 = (p.2 : ℕ) := by
    have hi := p.1.isLt
    change (4 * (p.2 : ℕ) + (p.1 : ℕ)) % 4 = (p.1 : ℕ) ∧
      (4 * (p.2 : ℕ) + (p.1 : ℕ)) / 4 = (p.2 : ℕ)
    constructor <;> omega
  have heval (i l : Fin 4) (x y : Fin n) :
      b (List.replicate (4 * n) true, (e (i, x) : ℕ), (e (l, y) : ℕ)) =
        f i l (a (List.replicate n true, (x : ℕ), (y : ℕ)))
          (a (List.replicate n true, (y : ℕ), (x : ℕ))) := by
    have hlen : 4 * n / 4 = n := by omega
    simp only [b, List.length_replicate, hlen, (hcoord (i, x)).1,
      (hcoord (i, x)).2, (hcoord (l, y)).1, (hcoord (l, y)).2] <;> rfl

  let L : SimpleGraph (Fin 4 × Fin n) := F.comap e
  let B : Fin 4 → SimpleGraph (Fin n) := fun i =>
    if i = 0 ∨ i = 3 then G else Gᶜ
  have hB (i : Fin 4) (x y : Fin n) :
      (B i).Adj x y ↔ (if i = 0 ∨ i = 3 then G.Adj x y else Gᶜ.Adj x y) := by
    by_cases hi : i = 0 ∨ i = 3 <;> simp [B, hi]
  have hL (i l : Fin 4) (x y : Fin n) :
      L.Adj (i, x) (l, y) ↔ (i = l ∧ (B i).Adj x y) ∨ path i l := by
    change F.Adj (e (i, x)) (e (l, y)) ↔ _
    simp only [F, hB, G, explicitGraph, SimpleGraph.fromRel_adj, heval,
      SimpleGraph.compl_adj, ne_eq, e.injective.eq_iff, Prod.mk.injEq]
    generalize a (List.replicate n true, (x : ℕ), (y : ℕ)) = p
    generalize a (List.replicate n true, (y : ℕ), (x : ℕ)) = q
    fin_cases i <;> fin_cases l <;> cases p <;> cases q <;>
      simp [f, path] <;> tauto

  let perm : Fin 4 ≃ Fin 4 :=
    { toFun := fun i => match i with
        | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 2
      invFun := fun i => match i with
        | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let σ : L ≃g Lᶜ :=
    { toEquiv := Equiv.prodCongr perm (Equiv.refl (Fin n))
      map_rel_iff' := by
        rintro ⟨i, x⟩ ⟨l, y⟩
        change Lᶜ.Adj (perm i, x) (perm l, y) ↔ L.Adj (i, x) (l, y)
        have hne : G.Adj x y → x ≠ y := G.ne_of_adj
        simp only [SimpleGraph.compl_adj, ne_eq, Prod.mk.injEq, hL, hB]
        fin_cases i <;> fin_cases l <;>
          simp [perm, path, SimpleGraph.compl_adj] <;> tauto }

  have hdiag (i : Fin 4) : path i i = false := by fin_cases i <;> decide
  have hm : 0 < m := by
    by_contra! hm
    have hz : 0 = m := by omega
    apply hG.1 ∅
    refine ⟨?_, by simpa using hz⟩
    intro x hx
    simp at hx
  have hcl : L.CliqueFree (2 * m) := by
    intro S ⟨hScl, hScard⟩
    have bound (r s : Fin 4) (hrs : path r s = false) (hsr : path s r = false) :
        (S.filter fun p => p.1 = r ∨ p.1 = s).card < m := by
      let T := S.filter fun p => p.1 = r ∨ p.1 = s
      change T.card < m
      by_contra! hge
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      have get (p : Fin 4 × Fin n) (hp : p ∈ T) :
          p ∈ S ∧ (p.1 = r ∨ p.1 = s) := Finset.mem_filter.mp hp
      have same (p : Fin 4 × Fin n) (hp : p ∈ T) : p.1 = u.1 := by
        by_contra hne
        have hpq : p ≠ u := fun h => hne (congrArg Prod.fst h)
        have h := (hL p.1 u.1 p.2 u.2).mp (hScl (get p hp).1 (get u hu).1 hpq)
        rcases h with ⟨heq, _⟩ | hpq'
        · exact hne heq
        · rcases (get p hp).2 with hpR | hpS <;>
            rcases (get u hu).2 with huR | huS
          · exact hne (hpR.trans huR.symm)
          · simpa [hpR, huS, hrs] using hpq'
          · simpa [hpS, huR, hsr] using hpq'
          · exact hne (hpS.trans huS.symm)
      let W := T.image Prod.snd
      have hinj : Set.InjOn Prod.snd (T : Set (Fin 4 × Fin n)) := by
        intro p hp q hq heq
        exact Prod.ext ((same p hp).trans (same q hq).symm) heq
      have hW : W.card = T.card := Finset.card_image_of_injOn hinj
      obtain ⟨Z, hZW, hZ⟩ := Finset.exists_subset_card_eq
        (show m ≤ W.card by rwa [hW])
      have hfree : (B u.1).CliqueFree m := by
        by_cases h : u.1 = 0 ∨ u.1 = 3
        · simpa [B, h] using hG.1
        · simpa [B, h] using hG.2
      apply hfree Z
      refine ⟨?_, hZ⟩
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hZW hx)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hZW hy)
      have hpq : p ≠ q := fun h => hxy (congrArg Prod.snd h)
      have h := (hL p.1 q.1 p.2 q.2).mp (hScl (get p hp).1 (get q hq).1 hpq)
      rw [same p hp, same q hq] at h
      simpa [hdiag] using h
    let U := S.filter fun p => p.1 = 0 ∨ p.1 = 2
    let V := S.filter fun p => p.1 = 1 ∨ p.1 = 3
    have hpart : S = U ∪ V := by
      ext ⟨i, x⟩
      fin_cases i <;> simp [U, V]
    have hd : Disjoint U V := by
      apply Finset.disjoint_left.2
      rintro ⟨i, x⟩ hu hv
      fin_cases i <;> simp [U, V] at hu hv
    have hcard : S.card = U.card + V.card := by
      rw [hpart, Finset.card_union_of_disjoint hd]
    have hU : U.card < m := bound 0 2 (by decide) (by decide)
    have hV : V.card < m := bound 1 3 (by decide) (by decide)
    omega

  let iso : L ≃g F :=
    { toEquiv := e
      map_rel_iff' := by intro p q; rfl }
  let isoC : Lᶜ ≃g Fᶜ :=
    { toEquiv := e
      map_rel_iff' := by
        intro p q
        change Fᶜ.Adj (e p) (e q) ↔ Lᶜ.Adj p q
        simp only [SimpleGraph.compl_adj, ne_eq, e.injective.eq_iff] <;> rfl }
  let M := ⌈(2 * c + 1) * (k : ℝ)⌉₊
  have hkR : (k : ℝ) = 2 + (j : ℝ) := by exact_mod_cast hk
  have hjR : 0 ≤ (j : ℝ) := by positivity
  have hceil : (m : ℝ) < c * (j : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hc.le hjR)
  have hreal : (2 : ℝ) * (m : ℝ) ≤ (2 * c + 1) * (k : ℝ) := by
    calc
      _ ≤ 2 * (c * (j : ℝ) + 1) := by linarith
      _ ≤ _ := by rw [hkR]; nlinarith only [hc, hjR]
  have hcast : ((2 * m : ℕ) : ℝ) ≤ (M : ℝ) := by
    push_cast
    exact hreal.trans (Nat.le_ceil _)
  have hM : 2 * m ≤ M := by exact_mod_cast hcast
  have hpow : (2 : ℕ) ^ k = 4 * n := by rw [hk, pow_add] <;> rfl
  rw [hpow]
  change Nonempty (F ≃g Fᶜ) ∧ F.CliqueFree M
  exact ⟨⟨iso.symm.trans (σ.trans isoC)⟩,
    (hcl.comap ⟨iso.symm.toEmbedding.toCopy⟩).mono hM⟩

end OMA.R_Erdos78_erdos_78_R1_H1_R1
