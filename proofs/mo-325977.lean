import OMAStatements.S_mo_325977
import Mathlib

namespace OMA.P_mo_325977

open OMA.S_mo_325977

-- Three pairs of variable layers are joined by hubs on layers 2 and 5.
-- The unused vertices on the hub layers are isolated.
abbrev V (t : ℕ) := Fin 8 × Fin (t + 1)

def hub (i : Fin 8) : Prop := i.val % 3 = 2

instance (i : Fin 8) : Decidable (hub i) := inferInstanceAs (Decidable (i.val % 3 = 2))

def forward {t : ℕ} (u v : V t) : Prop :=
  v.1.val = u.1.val + 1 ∧ (hub u.1 → u.2 = 0) ∧ (hub v.1 → v.2 = 0) ∧
    (¬ hub u.1 → ¬ hub v.1 → u.2 = v.2)

def graph (t : ℕ) : SimpleGraph (V t) where
  Adj u v := forward u v ∨ forward v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> have := h.1 <;> omega⟩

def pos {t : ℕ} (v : V t) : ℝ × ℝ := (v.1.val, v.2.val)

private theorem pos_inj (t : ℕ) : Function.Injective (@pos t) := by
  intro u v h
  apply Prod.ext <;> apply Fin.ext
  · have hx : (u.1.val : ℝ) = (v.1.val : ℝ) := congrArg Prod.fst h
    exact_mod_cast hx
  · have hy : (u.2.val : ℝ) = (v.2.val : ℝ) := congrArg Prod.snd h
    exact_mod_cast hy

private theorem coords {t : ℕ} {u v : V t} {z : ℝ × ℝ}
    (h : forward u v) (hz : z ∈ openSegment ℝ (pos u) (pos v)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z.1 = (u.1.val : ℝ) + r ∧
      z.2 = (1 - r) * (u.2.val : ℝ) + r * (v.2.val : ℝ) := by
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hx : (v.1.val : ℝ) = (u.1.val : ℝ) + 1 := by exact_mod_cast h.1
  refine ⟨r, hr.1, hr.2, ?_, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    change r * ((v.1.val : ℝ) - (u.1.val : ℝ)) + (u.1.val : ℝ) = _
    rw [hx]
    ring
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    change r * ((v.2.val : ℝ) - (u.2.val : ℝ)) + (u.2.val : ℝ) = _
    ring

private theorem unit_strip {a b : ℕ} {r s : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hs : 0 ≤ s) (hs' : s < 1) (h : (a : ℝ) + r = (b : ℝ) + s) : a = b := by
  by_contra hab
  rcases lt_or_gt_of_ne hab with hab | hab
  · have h' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith
  · have h' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith

private theorem no_vertex {t : ℕ} {u v w : V t} (h : forward u v) :
    pos w ∉ openSegment ℝ (pos u) (pos v) := by
  intro hw
  obtain ⟨r, hr, hr', hx, _⟩ := coords h hw
  have hx' : (w.1.val : ℝ) + 0 = (u.1.val : ℝ) + r := by simpa [pos] using hx
  have he := unit_strip (r := 0) (by norm_num) (by norm_num) hr.le hr' hx'
  rw [he] at hx'
  linarith

private theorem meeting {t : ℕ} {u v a b : V t} {z : ℝ × ℝ}
    (h : forward u v) (g : forward a b)
    (hz : z ∈ openSegment ℝ (pos u) (pos v))
    (hz' : z ∈ openSegment ℝ (pos a) (pos b)) : u = a ∧ v = b := by
  obtain ⟨r, hr, hr', hx, hy⟩ := coords h hz
  obtain ⟨s, hs, hs', hx', hy'⟩ := coords g hz'
  have hl := unit_strip hr.le hr' hs.le hs' (hx.symm.trans hx')
  have h₁ : u.1 = a.1 := Fin.ext hl
  have h₂ : v.1 = b.1 := Fin.ext (by rw [h.1, g.1, hl])
  have hrs : r = s := by rw [hl] at hx; linarith
  subst s
  have hh := hy.symm.trans hy'
  by_cases hu : hub u.1
  · have ha : hub a.1 := h₁ ▸ hu
    have hu0 := h.2.1 hu
    have ha0 := g.2.1 ha
    rw [hu0, ha0] at hh
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add] at hh
    have he := mul_left_cancel₀ hr.ne' hh
    exact ⟨Prod.ext h₁ (hu0.trans ha0.symm), Prod.ext h₂ (Fin.ext (by exact_mod_cast he))⟩
  by_cases hv : hub v.1
  · have hb : hub b.1 := h₂ ▸ hv
    have hv0 := h.2.2.1 hv
    have hb0 := g.2.2.1 hb
    rw [hv0, hb0] at hh
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] at hh
    have he := mul_left_cancel₀ (sub_ne_zero.mpr hr'.ne') hh
    exact ⟨Prod.ext h₁ (Fin.ext (by exact_mod_cast he)), Prod.ext h₂ (hv0.trans hb0.symm)⟩
  have hu' := h.2.2.2 hu hv
  have ha' := g.2.2.2 (h₁ ▸ hu) (h₂ ▸ hv)
  rw [← hu', ← ha'] at hh
  have he : (u.2.val : ℝ) = (a.2.val : ℝ) := by linarith
  have hyEq : u.2 = a.2 := Fin.ext (by exact_mod_cast he)
  exact ⟨Prod.ext h₁ hyEq, Prod.ext h₂ (hu'.symm.trans (hyEq.trans ha'))⟩

abbrev idx (t : ℕ) : V t ≃ Fin (8 * (t + 1)) := finProdFinEquiv

def G (t : ℕ) : SimpleGraph (Fin (8 * (t + 1))) := (graph t).comap (idx t).symm

private theorem planar (t : ℕ) : IsPlanar (G t) := by
  refine ⟨pos ∘ (idx t).symm, (pos_inj t).comp (idx t).symm.injective, ?_, ?_⟩
  · intro u v w h
    let e := (idx t).symm
    change forward (e u) (e v) ∨ forward (e v) (e u) at h
    rcases h with h | h
    · exact no_vertex h
    · rw [openSegment_symm]
      exact no_vertex h
  · intro u v a b h g hne
    let e := (idx t).symm
    change forward (e u) (e v) ∨ forward (e v) (e u) at h
    change forward (e a) (e b) ∨ forward (e b) (e a) at g
    rw [Set.disjoint_left]
    intro z hz hz'
    apply hne
    have same {x y x' y' : Fin (8 * (t + 1))} (hx : e x = e x') (hy : e y = e y') :
        s(x, y) = s(x', y') := by rw [e.injective hx, e.injective hy]
    rcases h with h | h <;> rcases g with g | g
    · exact (meeting h g hz hz').elim same
    · rw [openSegment_symm] at hz'
      exact (meeting h g hz hz').elim fun x y => (same x y).trans Sym2.eq_swap
    · rw [openSegment_symm] at hz
      exact (meeting h g hz hz').elim fun x y => Sym2.eq_swap.trans (same x y)
    · rw [openSegment_symm] at hz hz'
      exact (meeting h g hz hz').elim fun x y => same y x

def block (i : Fin 8) : Fin 3 := ⟨i.val / 3, by omega⟩

abbrev Choice (t : ℕ) := Fin 3 → Fin (t + 1)

def label {t : ℕ} (s : Choice t) (i : Fin 8) : Fin (t + 1) :=
  if hub i then 0 else s (block i)

def path {t : ℕ} (s : Choice t) (i : Fin 8) : V t := (i, label s i)

private theorem is_path {t : ℕ} (s : Choice t) : IsVertexPath (G t) (idx t ∘ path s) := by
  refine ⟨(idx t).injective.comp (fun _ _ h => congrArg Prod.fst h), ?_⟩
  intro i hi
  simp only [G, SimpleGraph.comap_adj, Function.comp_apply, Equiv.symm_apply_apply]
  left
  refine ⟨rfl, fun h => if_pos h, fun h => if_pos h, ?_⟩
  intro h g
  change ¬ hub ⟨i, Nat.lt_of_succ_lt hi⟩ at h
  change ¬ hub ⟨i + 1, hi⟩ at g
  simp only [path, label, if_neg h, if_neg g]
  apply congrArg s
  apply Fin.ext
  change ¬ i % 3 = 2 at h
  change ¬ (i + 1) % 3 = 2 at g
  change i / 3 = (i + 1) / 3
  omega

private theorem on_path {t : ℕ} {s : Choice t} {v : V t} (h : v ∈ Finset.univ.image (path s)) :
    v.2 = label s v.1 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  rfl

private theorem two_blocks : ∀ I : Finset (Fin 8), I.card = 5 →
    ∃ i ∈ I, ∃ j ∈ I, ¬ hub i ∧ ¬ hub j ∧ block i ≠ block j := by
  decide +kernel

noncomputable def covers {t : ℕ} (Q : Finset (V t)) : Finset (Choice t) := by
  classical
  exact Finset.univ.filter (fun s => Q ⊆ Finset.univ.image (path s))

private theorem mem_covers {t : ℕ} {Q : Finset (V t)} {s : Choice t} :
    s ∈ covers Q ↔ Q ⊆ Finset.univ.image (path s) := by
  classical
  simp [covers]

private theorem fiber_bound {t : ℕ} {Q : Finset (V t)} (hQ : Q.card = 5) :
    (covers Q).card ≤ t + 1 := by
  classical
  by_cases h : (covers Q).Nonempty
  · obtain ⟨s, hs⟩ := h
    have hsQ := mem_covers.mp hs
    have hinj : Set.InjOn Prod.fst (Q : Set (V t)) := by
      intro u hu v hv he
      exact Prod.ext he ((on_path (hsQ hu)).trans
        ((congrArg (label s) he).trans (on_path (hsQ hv)).symm))
    obtain ⟨i, hi, j, hj, hu, hv, hij⟩ := two_blocks (Q.image Prod.fst)
      ((Finset.card_image_of_injOn hinj).trans hQ)
    obtain ⟨u, huQ, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, hvQ, rfl⟩ := Finset.mem_image.mp hj
    have third : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, ∀ d : Fin 3, d = a ∨ d = b ∨ d = c := by decide
    obtain ⟨k, hk⟩ := third _ _ hij
    have hinj' : Set.InjOn (fun s : Choice t => s k) (covers Q : Set (Choice t)) := by
      intro x hx y hy hxy
      have eq_at {w : V t} (hw : w ∈ Q) (hwh : ¬ hub w.1) : x (block w.1) = y (block w.1) := by
        have ex := on_path (mem_covers.mp hx hw)
        have ey := on_path (mem_covers.mp hy hw)
        simpa only [label, if_neg hwh] using ex.symm.trans ey
      funext l
      rcases hk l with rfl | rfl | rfl
      · exact eq_at huQ hu
      · exact eq_at hvQ hv
      · exact hxy
    simpa using (Finset.card_le_card_of_injOn (fun s : Choice t => s k)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj')
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem cover_bound {t : ℕ} (F : Finset (Finset (V t)))
    (hF : ∀ Q ∈ F, Q.card = 5)
    (hc : ∀ s : Choice t, ∃ Q ∈ F, Q ⊆ Finset.univ.image (path s)) :
    (t + 1) ^ 3 ≤ F.card * (t + 1) := by
  classical
  calc
    (t + 1) ^ 3 = (Finset.univ : Finset (Choice t)).card := by simp [Choice]
    _ ≤ (F.biUnion covers).card := Finset.card_le_card (by
      intro s _
      obtain ⟨Q, hQ, hs⟩ := hc s
      exact Finset.mem_biUnion.mpr ⟨Q, hQ, mem_covers.mpr hs⟩)
    _ ≤ ∑ Q ∈ F, (covers Q).card := Finset.card_biUnion_le
    _ ≤ ∑ _Q ∈ F, (t + 1) := Finset.sum_le_sum (fun Q hQ => fiber_bound (hF Q hQ))
    _ = _ := by simp [Nat.mul_comm]

end OMA.P_mo_325977

open OMA.P_mo_325977 OMA.S_mo_325977 in
theorem OMA.solution : type_of% @OMA.S_mo_325977.main := by
  classical
  intro h
  obtain ⟨C, N, h⟩ := h 5 (by decide)
  let t := max N (8 * C)
  have hN : N ≤ t := le_max_left _ _
  have hC : 8 * C ≤ t := le_max_right _ _
  obtain ⟨F, hcard, hF, hcover⟩ := h (8 * (t + 1)) (by omega) (G t) (planar t)
  let e := (idx t).symm.toEmbedding
  let family := F.image (fun Q => Q.map e)
  have low := cover_bound family (by
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    simpa using hF P hP) (by
    intro s
    obtain ⟨Q, hQ, hsub⟩ := hcover (idx t ∘ path s) (is_path s)
    refine ⟨Q.map e, Finset.mem_image.mpr ⟨Q, hQ, rfl⟩, ?_⟩
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hsub hw)
    exact Finset.mem_image.mpr ⟨i, hi, by simp [e]⟩)
  have upper : family.card ≤ C * (8 * (t + 1)) := Finset.card_image_le.trans hcard
  rw [pow_succ] at low
  have hsq := Nat.le_of_mul_le_mul_right low (by omega : 0 < t + 1)
  have hlt : C * (8 * (t + 1)) < (t + 1) ^ 2 := calc
    C * (8 * (t + 1)) = (8 * C) * (t + 1) := by ring
    _ < (t + 1) * (t + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = _ := (pow_two _).symm
  exact (not_lt_of_ge (hsq.trans upper)) hlt
