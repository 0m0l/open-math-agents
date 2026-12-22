import OMAStatements.S_mo_85054

-- Problem: maximum number of proper 4-colorings of a tree on n vertices (MathOverflow 85054)
-- Credit: @yhay81
-- Proof: encoding a coloring by the root color and, for each other vertex, its color relative to
-- its parent (3 choices) is injective, giving <= 4 * 3^(n-1); the star graph attains it.

namespace OMA.P85054

open SimpleGraph

/-- Code of a color `a ≠ b` among the three colors different from `b`. -/
def code (a b : Fin 4) : Fin 3 :=
  ⟨if a.val < b.val then a.val else a.val - 1, by
    have := a.isLt; have := b.isLt; split_ifs <;> omega⟩

theorem code_inj {a a' b : Fin 4} (ha : a ≠ b) (ha' : a' ≠ b) (h : code a b = code a' b) :
    a = a' := by
  have h' := congrArg Fin.val h
  simp only [code] at h'
  have h1 : a.val ≠ b.val := fun e => ha (Fin.ext e)
  have h2 : a'.val ≠ b.val := fun e => ha' (Fin.ext e)
  apply Fin.ext
  split_ifs at h' <;> omega

/-- The inverse: the color with code `k` relative to `b`. -/
def decode (k : Fin 3) (b : Fin 4) : Fin 4 :=
  ⟨if k.val < b.val then k.val else k.val + 1, by
    have := k.isLt; have := b.isLt; split_ifs <;> omega⟩

theorem decode_ne (k : Fin 3) (b : Fin 4) : decode k b ≠ b := by
  intro h
  have h' := congrArg Fin.val h
  simp only [decode] at h'
  split_ifs at h' <;> omega

theorem decode_inj {k k' : Fin 3} (b : Fin 4) (h : decode k b = decode k' b) : k = k' := by
  have h' := congrArg Fin.val h
  simp only [decode] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

theorem parent {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (r v : Fin n) (hv : v ≠ r) :
    ∃ u, G.Adj v u ∧ G.dist u r < G.dist v r := by
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist v r
  cases w with
  | nil => exact absurd rfl hv
  | cons h w' =>
    refine ⟨_, h, ?_⟩
    have h1 := dist_le w'
    simp only [Walk.length_cons] at hw
    omega

theorem upper {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (hT : G.IsTree) :
    Nat.card (G.Coloring (Fin 4)) ≤ 4 * 3 ^ (n - 1) := by
  classical
  let r : Fin n := ⟨0, hn⟩
  have hG := hT.isConnected
  choose p hp using fun v : {v : Fin n // v ≠ r} => parent G hG r v.1 v.2
  let enc : G.Coloring (Fin 4) → Fin 4 × ({v : Fin n // v ≠ r} → Fin 3) :=
    fun c => (c r, fun v => code (c v.1) (c (p v)))
  have hinj : Function.Injective enc := by
    intro c1 c2 h
    have h1 : c1 r = c2 r := congrArg Prod.fst h
    have h2 : ∀ v : {v : Fin n // v ≠ r}, code (c1 v.1) (c1 (p v)) = code (c2 v.1) (c2 (p v)) :=
      fun v => congrFun (congrArg Prod.snd h) v
    have key : ∀ d : ℕ, ∀ v : Fin n, G.dist v r = d → c1 v = c2 v := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro v hv
        by_cases hvr : v = r
        · rw [hvr]; exact h1
        · let vv : {v : Fin n // v ≠ r} := ⟨v, hvr⟩
          have hpar := hp vv
          have hpe : c1 (p vv) = c2 (p vv) := ih _ (hv ▸ hpar.2) _ rfl
          have hv2 : c2 v ≠ c1 (p vv) := by rw [hpe]; exact c2.valid hpar.1
          have this' : code (c1 v) (c1 (p vv)) = code (c2 v) (c1 (p vv)) := by
            rw [h2 vv, hpe]
          exact code_inj (c1.valid hpar.1) hv2 this'
    apply RelHom.ext
    intro v
    exact key _ v rfl
  have := Nat.card_le_card_of_injective enc hinj
  rw [Nat.card_eq_fintype_card (α := Fin 4 × ({v : Fin n // v ≠ r} → Fin 3))] at this
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at this
  have hc : Fintype.card {v : Fin n // v ≠ r} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  rw [hc] at this
  exact this

theorem lower {n : ℕ} (hn : 0 < n) :
    4 * 3 ^ (n - 1) ≤ Nat.card ((starGraph (⟨0, hn⟩ : Fin n)).Coloring (Fin 4)) := by
  classical
  let r : Fin n := ⟨0, hn⟩
  let dec : Fin 4 × ({v : Fin n // v ≠ r} → Fin 3) → (starGraph r).Coloring (Fin 4) :=
    fun x => Coloring.mk (fun v => if hv : v = r then x.1 else decode (x.2 ⟨v, hv⟩) x.1) (by
      intro v w hvw
      rw [starGraph_adj] at hvw
      obtain ⟨hne, hor⟩ := hvw
      rcases hor with rfl | rfl
      · have hw : w ≠ r := fun e => hne e.symm
        simp only [dif_pos rfl, dif_neg hw]
        exact (decode_ne _ _).symm
      · have hv : v ≠ r := hne
        simp only [dif_pos rfl, dif_neg hv]
        exact decode_ne _ _)
  have hinj : Function.Injective dec := by
    intro x y h
    have hc : ∀ v, dec x v = dec y v := fun v => by rw [h]
    have h1 : x.1 = y.1 := by
      have := hc r
      change (if h : r = r then x.1 else decode (x.2 ⟨r, h⟩) x.1) =
        (if h : r = r then y.1 else decode (y.2 ⟨r, h⟩) y.1) at this
      simpa using this
    ext1
    · exact h1
    · funext v
      have := hc v.1
      change (if h : v.1 = r then x.1 else decode (x.2 ⟨v.1, h⟩) x.1) =
        (if h : v.1 = r then y.1 else decode (y.2 ⟨v.1, h⟩) y.1) at this
      rw [dif_neg v.2, dif_neg v.2, h1] at this
      exact decode_inj _ this
  have := Nat.card_le_card_of_injective dec hinj
  rw [Nat.card_eq_fintype_card (α := Fin 4 × ({v : Fin n // v ≠ r} → Fin 3))] at this
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at this
  have hc : Fintype.card {v : Fin n // v ≠ r} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  rw [hc] at this
  exact this

end OMA.P85054

open OMA.S_mo_85054 OMA.P85054 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_85054.main := by
  intro n hn
  refine ⟨⟨starGraph (⟨0, hn⟩ : Fin n), isTree_starGraph _, ?_⟩, ?_⟩
  · exact le_antisymm (lower hn) (upper hn _ (isTree_starGraph _))
  · rintro k ⟨G, hG, rfl⟩
    exact upper hn G hG
