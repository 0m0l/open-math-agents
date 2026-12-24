import OMAReductions.R_arxiv_2607_23004_R1_H4_R1

-- Reduction arxiv-2607.23004.R1.H4.R1.H2.R2 of step arxiv-2607.23004.R1.H4.R1.H2
-- Credit: @para1lel

namespace OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R2
open Finset OMA.S_arxiv_2607_23004
open scoped Classical

/-!
Signed incidence on the 13-point interval.

The obstruction records are based on the proposed rank hypothesis of PR #268518
(@asieke, @jgabel27). Here the rank estimate is proved. The only hypotheses concern
finite common neighborhoods after pinning at most twelve rows. Their split is by
length of the underlying windows, irrespective of the type of trace used.

* A row is a 13-bit word with the low bit indexing the point 1. The table A
  consists of the 204 nonempty APs. A record (p,l,r,u) gives a window, two
  coarse traces and a right-hand companion. G consists of the APs of size ≥ 6.
* In each row take incidences of the empty set, the 78 pairs, and eleven long
  windows P with sign +1. The 90 APs T of lengths 1,3,4,6,8,12 have sign -1.
  Their signed Gram matrix is diagonal with nonnegative entries. The kernel
  checks every diagonal entry by packing its unsigned summands in base 256.
* Use the empty and pair coordinates and one coordinate per active record.
  If a linear combination of rows vanishes there, each long positive moment
  is bounded by its own distinct negative moment. Equality forces support on
  AP rows only. A maximal surviving AP of length ≥ 6 forces a counted record.
  A sparse inverse of the inclusion matrix on the smaller APs leaves only
  fifteen possible moments. The absence of singletons and of a common point
  eliminates these. This yields the numerical bound 79 plus the record count.
* Any putative 83-clique therefore supplies four records, with at most three
  witnesses each. The remaining clique is in their common neighborhood.
  H1 and H2 are explicit finite tests on that smaller graph. Neither assumes
  the signed rank estimate, the nonstarred condition or any size-layer bound.
-/



/-- The column coordinates are sums of row weights over supersets. -/
private lemma rank_of_moments (V C : Finset ℕ)
    (kernel : ∀ f : ℕ → ℚ, (∀ x, x ∉ V → f x = 0) →
      ∀ m : ℕ → ℚ, (∀ p, m p = ∑ x ∈ V, if x &&& p = p then f x else 0) →
      (∀ p ∈ C, m p = 0) → ∀ x, f x = 0) : V.card ≤ C.card := by
  let L : (V → ℚ) →ₗ[ℚ] (C → ℚ) := {
    toFun := fun v p => ∑ x : V, if x.val &&& p.val = p.val then v x else 0
    map_add' := by
      intro u v
      ext p
      simp only [Pi.add_apply, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      split <;> simp
    map_smul' := by
      intro a v
      ext p
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro x _
      split <;> simp }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    let f (x : ℕ) : ℚ := if h : x ∈ V then v ⟨x,h⟩ else 0
    let m (p : ℕ) := ∑ x ∈ V, if x &&& p = p then f x else 0
    have hzero (p) (hp : p ∈ C) : m p = 0 := by
      have := congrFun hv ⟨p,hp⟩
      change (∑ x : V, if x.val &&& p = p then v x else 0) = 0 at this
      unfold m
      rw [← sum_attach]
      simpa only [f, dif_pos (Subtype.property _), attach_eq_univ] using this
    have h := kernel f (by intro x hx; simp [f,hx]) m (fun _ => rfl) hzero
    ext x
    simpa [f] using h x.val
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

private lemma energy (V D : Finset ℕ) (f m : ℕ → ℚ)
    (hm : ∀ p, m p = ∑ x ∈ V, if x &&& p = p then f x else 0) :
    ∑ p ∈ D, (m p)^2 = ∑ x ∈ V, ∑ y ∈ V, f x * f y *
      ((D.filter fun p => (x &&& y) &&& p = p).card : ℚ) := by
  simp only [hm,pow_two,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [card_filter,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have eq : (x &&& y) &&& p = p ↔ x &&& p = p ∧ y &&& p = p := by
    constructor
    · intro e
      constructor
      · calc
          _ = x &&& ((x &&& y) &&& p) := congrArg (x &&& ·) e.symm
          _ = p := by rw [← Nat.and_assoc, ← Nat.and_assoc, Nat.and_self, e]
      · calc
          _ = y &&& ((x &&& y) &&& p) := congrArg (y &&& ·) e.symm
          _ = p := by rw [Nat.and_comm x y, ← Nat.and_assoc, ← Nat.and_assoc,
            Nat.and_self, Nat.and_comm y x, e]
    · rintro ⟨a,b⟩
      rw [Nat.and_assoc,b,a]
  by_cases u : x &&& p = p <;> by_cases v : y &&& p = p <;> simp [eq,u,v]

private lemma diagonal (V A B P T : Finset ℕ) (f m : ℕ → ℚ)
    (hm : ∀ p, m p = ∑ x ∈ V, if x &&& p = p then f x else 0)
    (zero : ∀ p ∈ B, m p = 0) (small : ∀ x ∈ V, x < 8192)
    (meet : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x &&& y ∈ A)
    (table : ∀ z < 8192,
      let a := (B.filter fun p => z &&& p = p).card + (P.filter fun p => z &&& p = p).card
      let b := (T.filter fun p => z &&& p = p).card
      (a = b ∧ z ∈ A) ∨ (b < a ∧ z ∉ A))
    (hs : ∑ p ∈ P, m p ^ 2 ≤ ∑ p ∈ T, m p ^ 2) :
    (∀ x ∈ V, x ∉ A → f x = 0) ∧ (∑ p ∈ T, m p ^ 2 = ∑ p ∈ P, m p ^ 2) := by
  let w (x y : ℕ) : ℚ := f x * f y *
    (((B.filter fun p => (x &&& y) &&& p = p).card : ℚ) +
      ((P.filter fun p => (x &&& y) &&& p = p).card : ℚ) -
      ((T.filter fun p => (x &&& y) &&& p = p).card : ℚ))
  have hdiag : ∑ x ∈ V, w x x = (∑ p ∈ P, m p ^ 2) - ∑ p ∈ T, m p ^ 2 := by
    have hb : ∑ p ∈ B, m p ^ 2 = 0 := sum_eq_zero fun p hp => by rw [zero p hp]; norm_num
    rw [← zero_add (∑ p ∈ P, m p ^ 2), ← hb, energy _ _ f m hm, energy _ P f m hm,
      energy _ T f m hm, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    rw [← sum_add_distrib, ← sum_sub_distrib]
    simp only [← mul_add, ← mul_sub]
    symm
    refine sum_eq_single_of_mem x hx ?_
    intro y hy hne
    have h := table (x &&& y) (Nat.and_le_left.trans_lt (small x hx))
    have e := (h.resolve_right fun h' => h'.2 (meet x hx y hy (Ne.symm hne))).1
    rw [← Nat.cast_add, e, sub_self,mul_zero]
  have hn : ∀ x ∈ V, 0 ≤ w x x := by
    intro x hx
    have h := table x (small x hx)
    unfold w
    rw [Nat.and_self, ← Nat.cast_add]
    exact mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr
      (h.elim (fun h => h.1.ge) (fun h => h.1.le))))
  have he : ∑ x ∈ V, w x x = 0 := le_antisymm (hdiag.le.trans (sub_nonpos.mpr hs))
    (sum_nonneg hn)
  refine ⟨?_, (sub_eq_zero.mp (hdiag.symm.trans he)).symm⟩
  intro x hx hx'
  have e := (sum_eq_zero_iff_of_nonneg hn).mp he x hx
  unfold w at e
  rw [Nat.and_self, ← Nat.cast_add] at e
  have h := ((table x (small x hx)).resolve_left fun h => hx' h.2).1
  have eq := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (ne_of_gt
    (Nat.cast_lt.mpr h)))
  exact mul_self_eq_zero.mp eq

private lemma and_trans {a b c : ℕ} (ha : a &&& b = b) (hb : b &&& c = c) :
    a &&& c = c := by
  calc
    _ = a &&& (b &&& c) := congrArg (a &&& ·) hb.symm
    _ = c := by rw [← Nat.and_assoc,ha,hb]

/-- If a full window occurs but one of its two proper coarse traces does not,
its moment agrees with the negative column for that coarse trace. -/
private lemma transfer (V A : Finset ℕ) (f m : ℕ → ℚ) (p t : ℕ)
    (hm : ∀ a, m a = ∑ x ∈ V, if x &&& a = a then f x else 0)
    (meet : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x &&& y ∈ A)
    (full : ∃ x ∈ V, x &&& p = p) (absent : ∀ x ∈ V, x &&& p ≠ t)
    (ht : p &&& t = t)
    (tr : ∀ b ∈ A, b &&& t = t → b &&& p = p ∨ b &&& p = t) : m t = m p := by
  obtain ⟨x,hx,hxp⟩ := full
  rw [hm,hm]
  apply sum_congr rfl
  intro y hy
  have e : y &&& t = t ↔ y &&& p = p := by
    refine ⟨fun h => ?_, fun h => and_trans h ht⟩
    by_cases he : y = x
    · exact he.symm ▸ hxp
    have u := tr _ (meet y hy x hx he) (by rw [Nat.and_assoc, and_trans hxp ht, h])
    rw [Nat.and_assoc,hxp] at u
    exact u.resolve_right (absent y hy)
  simp only [e]

/-- Pair each positive long window with a distinct negative column. Equality in the
energy comparison kills all the unused columns, and all rows outside the AP table. -/
private lemma matched (V A B P T : Finset ℕ) (Q : Finset (ℕ × ℕ × ℕ × ℕ))
    (f m : ℕ → ℚ) (hm : ∀ p, m p = ∑ x ∈ V, if x &&& p = p then f x else 0)
    (zero : ∀ p ∈ B, m p = 0) (small : ∀ x ∈ V, x < 8192)
    (meet : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x &&& y ∈ A)
    (table : ∀ z < 8192,
      let a := (B.filter fun p => z &&& p = p).card + (P.filter fun p => z &&& p = p).card
      let b := (T.filter fun p => z &&& p = p).card
      (a = b ∧ z ∈ A) ∨ (b < a ∧ z ∉ A))
    (hp : Q.image Prod.fst = P) (hi : ∀ a ∈ Q, ∀ b ∈ Q, a.1 = b.1 → a = b)
    (hdis : ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ ({a.2.1,a.2.2.1} : Finset ℕ),
      t ∈ ({b.2.1,b.2.2.1} : Finset ℕ) → a = b)
    (htr : ∀ a ∈ Q, ∀ t ∈ ({a.2.1,a.2.2.1} : Finset ℕ), t ∈ T ∧ a.1 &&& t = t ∧
      ∀ b ∈ A, b &&& t = t → b &&& a.1 = a.1 ∨ b &&& a.1 = t)
    (hw : ∀ a ∈ Q, m a.1 ≠ 0 →
      ¬ ∀ t ∈ ({a.1,a.2.1,a.2.2.1} : Finset ℕ), ∃ x ∈ V, x &&& a.1 = t) :
    (∀ x ∈ V, x ∉ A → f x = 0) ∧
    ∃ d : (ℕ × ℕ × ℕ × ℕ) → ℕ, (∀ r ∈ Q, d r ∈ ({r.2.1,r.2.2.1} : Finset ℕ)) ∧
      ∀ t ∈ T, m t ≠ 0 → ∃ r ∈ Q, d r = t ∧ m r.1 ≠ 0 := by
  have hd : ∀ r ∈ Q, ∃ t ∈ ({r.2.1,r.2.2.1} : Finset ℕ), m r.1 ^ 2 ≤ m t ^ 2 := by
    intro r hr
    by_cases e : m r.1 = 0
    · exact ⟨r.2.1,by simp, by rw [e,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _⟩
    have full : ∃ x ∈ V, x &&& r.1 = r.1 := by
      by_contra! hn
      exact e ((hm _).trans (sum_eq_zero fun x hx => if_neg (hn x hx)))
    have h := hw r hr e
    push Not at h
    obtain ⟨t,ht,hu⟩ := h
    have hne : t ≠ r.1 := by
      obtain ⟨x,hx,hx'⟩ := full
      exact fun c => hu x hx (hx'.trans c.symm)
    have ht' := (mem_insert.mp ht).resolve_left hne
    have z := htr r hr t ht'
    exact ⟨t,ht',by rw [transfer V A f m r.1 t hm meet full hu z.2.1 z.2.2]⟩
  choose! d hd1 hd2 using hd
  have dinj : Set.InjOn d ↑Q := fun a ha b hb h =>
    hdis a ha b hb (d a) (hd1 a ha) (by rw [h]; exact hd1 b hb)
  have hsub : Q.image d ⊆ T := image_subset_iff.mpr fun r hr =>
    (htr r hr _ (hd1 r hr)).1
  let g (p : ℕ) := m p ^ 2
  have norm : ∑ p ∈ P, g p ≤ ∑ p ∈ T, g p := by
    rw [← hp, sum_image (show Set.InjOn Prod.fst ↑Q from fun a ha b hb => hi a ha b hb)]
    refine (sum_le_sum hd2).trans ?_
    change ∑ r ∈ Q, g (d r) ≤ ∑ p ∈ T, g p
    rw [← sum_image dinj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  obtain ⟨hf,he⟩ := diagonal V A B P T f m hm zero small meet table norm
  refine ⟨hf,d,hd1,?_⟩
  intro t ht ht'
  have hsum : (∑ p ∈ T \ Q.image d, g p) + ∑ r ∈ Q, (g (d r) - g r.1) = 0 := by
    rw [sum_sub_distrib, ← sum_image dinj,
      ← sum_image (g := Prod.fst) (f := g) (show Set.InjOn Prod.fst ↑Q from
        fun a ha b hb => hi a ha b hb), hp, ← add_sub_assoc, sum_sdiff hsub]
    exact sub_eq_zero.mpr he
  have h1 : 0 ≤ ∑ p ∈ T \ Q.image d, g p := sum_nonneg fun p _ => sq_nonneg _
  have h2 : 0 ≤ ∑ r ∈ Q, (g (d r) - g r.1) := sum_nonneg fun r hr => sub_nonneg.mpr (hd2 r hr)
  have hd' : t ∈ Q.image d := by
    by_contra h
    have hl := (sum_eq_zero_iff_of_nonneg (s := T \ Q.image d) (f := g)
      (fun p _ => sq_nonneg _)).mp (by linarith) t (mem_sdiff.mpr ⟨ht,h⟩)
    exact pow_ne_zero 2 ht' hl
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hd'
  refine ⟨r,hr,rfl,fun h => ?_⟩
  have hl := (sum_eq_zero_iff_of_nonneg (s := Q) (f := fun r => g (d r) - g r.1)
    (fun r hr => sub_nonneg.mpr (hd2 r hr))).mp (by linarith) r hr
  apply pow_ne_zero 2 ht'
  exact (sub_eq_zero.mp hl).trans (by unfold g; rw [h]; norm_num)

/-- Take the numerically largest AP row with at least six points and nonzero
coefficient. Its moment is its own coefficient. Unless the record is already
counted it must force the designated right window and a proper coarse trace. -/
private lemma large_rows (V A T G : Finset ℕ) (R Q : Finset (ℕ × ℕ × ℕ × ℕ))
    (f m : ℕ → ℚ) (hm : ∀ p, m p = ∑ x ∈ V, if x &&& p = p then f x else 0)
    (supp : ∀ x, x ∉ V → f x = 0) (ha : ∀ x ∈ V, x ∉ A → f x = 0)
    (d : (ℕ × ℕ × ℕ × ℕ) → ℕ)
    (hd : ∀ r ∈ Q, d r ∈ ({r.2.1,r.2.2.1} : Finset ℕ))
    (neg : ∀ t ∈ T, m t ≠ 0 → ∃ r ∈ Q, d r = t ∧ m r.1 ≠ 0)
    (cut : ∀ r ∈ R, m r.1 ≠ 0 →
      ¬ (r.1 ∈ V ∧ r.2.2.2 ∈ V ∧ ∃ x ∈ V, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))
    (ups : ∀ p ∈ G, ∀ z ∈ A, z &&& p = p → z ∈ G)
    (rows : ∀ p ∈ G, p ∈ T ∨ ∃ r ∈ R, r.1 = p)
    (lg : ∀ q ∈ Q, q.1 ∈ G ∧ q.2.1 < q.1 ∧ q.2.2.1 < q.1)
    (right : ∀ r ∈ R, r.2.2.2 = r.1 ∨
      (r.2.2.2 ∈ G ∧ r.2.2.2 ∈ T ∧ r.1 &&& r.2.2.2 = r.2.2.2 ∧
        (∀ z ∈ G, z ≤ r.1 → z &&& r.2.2.2 = r.2.2.2 → z = r.2.2.2 ∨ z = r.1) ∧
        ∀ q ∈ Q, r.2.2.2 ∈ ({q.2.1,q.2.2.1} : Finset ℕ) → r.1 < q.1))
    (coarse : ∀ r ∈ R, r.1 = r.2.1 ∨ ∀ u ∈ ({r.2.1,r.2.2.1} : Finset ℕ),
      ∃ t ∈ T, r.1 &&& t = t ∧
        (∀ b ∈ A, b &&& t = t → b &&& r.1 = r.1 ∨ b &&& r.1 = r.2.1 ∨ b &&& r.1 = r.2.2.1) ∧
        ∀ q ∈ Q, t ∈ ({q.2.1,q.2.2.1} : Finset ℕ) → q = r ∧ t ≠ u) : ∀ p ∈ G, f p = 0 := by
  by_contra! h
  obtain ⟨p,hp,hpn⟩ := h
  obtain ⟨a,ha',hmax⟩ := exists_max_image (G.filter fun z => f z ≠ 0) id
    ⟨p,mem_filter.mpr ⟨hp,hpn⟩⟩
  obtain ⟨hga,hfa⟩ := mem_filter.mp ha'
  have hva : a ∈ V := Classical.byContradiction fun h => hfa (supp a h)
  have bound (b) (hb : b ∈ G) (x) (hx : x ∈ V) (hfx : f x ≠ 0)
      (hxb : x &&& b = b) : x ∈ G ∧ x ≤ a := by
    have h' := ups b hb x (Classical.byContradiction fun h => hfx (ha x hx h)) hxb
    exact ⟨h',hmax x (mem_filter.mpr ⟨h',hfx⟩)⟩
  have hma : m a ≠ 0 := by
    rw [hm,sum_eq_single_of_mem a hva]
    · simpa using hfa
    intro x hx hne
    split
    · rename_i hxa
      by_contra hfx
      exact hne (le_antisymm (bound a hga x hx hfx hxa).2
        ((le_of_eq hxa.symm).trans Nat.and_le_left))
    · rfl
  have top (q) (hq : q ∈ Q) (hn : m q.1 ≠ 0) : q.1 ≤ a := by
    by_contra h
    apply hn
    rw [hm]
    apply sum_eq_zero
    intro x hx
    split
    · rename_i hxb
      by_contra hfx
      exact h ((show q.1 ≤ x by exact (le_of_eq hxb.symm).trans Nat.and_le_left).trans
        (bound q.1 (lg q hq).1 x hx hfx hxb).2)
    · rfl
  rcases rows a hga with ht | ⟨r,hr,eq⟩
  · obtain ⟨q,hq,hqd,hqn⟩ := neg a ht hma
    have hd' := hd q hq
    rw [hqd,mem_insert,mem_singleton] at hd'
    exact (show a < q.1 from hd'.elim (fun e => e.symm ▸ (lg q hq).2.1)
      (fun e => e.symm ▸ (lg q hq).2.2)).not_ge (top q hq hqn)
  subst a
  apply cut r hr hma
  refine ⟨hva,?_,?_⟩
  · rcases right r hr with same | ⟨hu,hu',hru,huq,huq'⟩
    · rwa [same]
    have mz : m r.2.2.2 = 0 := by
      by_contra ne
      obtain ⟨q,hq,hqd,hqn⟩ := neg _ hu' ne
      exact (huq' q hq (hqd ▸ hd q hq)).not_ge (top q hq hqn)
    by_contra bad
    rw [hm,sum_eq_single_of_mem r.1 hva,if_pos hru] at mz
    · exact hfa mz
    intro x hx hne
    split
    · rename_i hxb
      by_contra hfx
      obtain ⟨hg,hle⟩ := bound _ hu x hx hfx hxb
      exact bad (((huq x hg hle hxb).resolve_right hne) ▸ hx)
    · rfl
  · rcases coarse r hr with same | hc
    · exact ⟨r.1,hva,Classical.byContradiction fun h => hfa (ha _ hva h),fun _ => le_rfl, Or.inl (by rw [Nat.and_self]; exact same)⟩
    let u := if r ∈ Q then d r else r.2.1
    have hu : u ∈ ({r.2.1,r.2.2.1} : Finset ℕ) := by
      unfold u
      split
      · exact hd r (by assumption)
      · simp
    obtain ⟨t,ht,hpt,htz,hq'⟩ := hc u hu
    have mz : m t = 0 := by
      by_contra ne
      obtain ⟨q,hq,hqd,_⟩ := neg _ ht ne
      obtain ⟨rfl,hne⟩ := hq' q hq (hqd ▸ hd q hq)
      exact hne (by simp [u,hq,hqd])
    by_contra no
    rw [hm,sum_eq_single_of_mem r.1 hva,if_pos hpt] at mz
    · exact hfa mz
    intro x hx hne
    split
    · rename_i hxb
      by_contra hfx
      have hxA : x ∈ A := Classical.byContradiction fun h => hfx (ha _ hx h)
      rcases htz x hxA hxb with h | h
      · exact hne (le_antisymm (bound _ hga x hx hfx h).2 ((le_of_eq h.symm).trans Nat.and_le_left))
      · exact no ⟨x,hx,hxA,fun hg => hmax _ (mem_filter.mpr ⟨hg,hfx⟩),h⟩
    · rfl

/-- Eleven positive long columns cost at most one independent condition per active
record. The ten other long columns enter only in the equality case. -/
private lemma rank_from_tables (V A B P T G K F S : Finset ℕ)
    (Q R : Finset (ℕ × ℕ × ℕ × ℕ))
    (small : ∀ x ∈ V, x < 8192)
    (meet : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x &&& y ∈ A)
    (avoid : ∀ c ∈ S, ∃ x ∈ V, x &&& c = 0)
    (single : ∀ c ∈ S, c ∉ V)
    (table : ∀ z < 8192,
      let a := (B.filter fun p => z &&& p = p).card + (P.filter fun p => z &&& p = p).card
      let b := (T.filter fun p => z &&& p = p).card
      (a = b ∧ z ∈ A) ∨ (b < a ∧ z ∉ A))
    (hp : Q.image Prod.fst = P) (hi : ∀ a ∈ Q, ∀ b ∈ Q, a.1 = b.1 → a = b)
    (hdis : ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ ({a.2.1,a.2.2.1} : Finset ℕ),
      t ∈ ({b.2.1,b.2.2.1} : Finset ℕ) → a = b)
    (htr : ∀ a ∈ Q, ∀ t ∈ ({a.2.1,a.2.2.1} : Finset ℕ), t ∈ T ∧ a.1 &&& t = t ∧
      ∀ b ∈ A, b &&& t = t → b &&& a.1 = a.1 ∨ b &&& a.1 = t)
    (ups : ∀ p ∈ G, ∀ z ∈ A, z &&& p = p → z ∈ G)
    (rows : ∀ p ∈ G, p ∈ T ∨ ∃ r ∈ R, r.1 = p)
    (lg : ∀ q ∈ Q, q.1 ∈ G ∧ q.2.1 < q.1 ∧ q.2.2.1 < q.1)
    (right : ∀ r ∈ R, r.2.2.2 = r.1 ∨
      (r.2.2.2 ∈ G ∧ r.2.2.2 ∈ T ∧ r.1 &&& r.2.2.2 = r.2.2.2 ∧
        (∀ z ∈ G, z ≤ r.1 → z &&& r.2.2.2 = r.2.2.2 → z = r.2.2.2 ∨ z = r.1) ∧
        ∀ q ∈ Q, r.2.2.2 ∈ ({q.2.1,q.2.2.1} : Finset ℕ) → r.1 < q.1))
    (coarse : ∀ r ∈ R, r.1 = r.2.1 ∨ ∀ u ∈ ({r.2.1,r.2.2.1} : Finset ℕ),
      ∃ t ∈ T, r.1 &&& t = t ∧
        (∀ b ∈ A, b &&& t = t → b &&& r.1 = r.1 ∨ b &&& r.1 = r.2.1 ∨ b &&& r.1 = r.2.2.1) ∧
        ∀ q ∈ Q, t ∈ ({q.2.1,q.2.2.1} : Finset ℕ) → q = r ∧ t ≠ u)
    (hk : ∀ p ∈ A, p ∉ G ↔ p ∈ K)
    (hk2 : ∀ p ∈ K, p ∉ F → p ∈ B ∨ p ∈ T)
    (hqr : ∀ r ∈ Q, r ∈ R ∧ r.1 ∈ P)
    (hs : B.card = 79)
    (res : ∀ f m : ℕ → ℚ, (∀ x, x ∉ V → f x = 0) →
      (∀ c ∈ S, ∃ x ∈ V, x &&& c = 0) → (∀ c ∈ S, c ∉ V) →
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → x &&& y ∈ A) →
      (∀ p, m p = ∑ x ∈ K, if x &&& p = p then f x else 0) →
      (∀ p ∈ K, p ∉ F → m p = 0) → ∀ p ∈ K, f p = 0) :
    V.card ≤ 79 + (R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ V, x &&& r.1 = t) ∨
      (r.1 ∈ V ∧ r.2.2.2 ∈ V ∧ ∃ x ∈ V, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))).card := by
  let D := R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ V, x &&& r.1 = t) ∨
      (r.1 ∈ V ∧ r.2.2.2 ∈ V ∧ ∃ x ∈ V, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))
  let C := B ∪ D.image Prod.fst
  have hC : C.card ≤ 79 + D.card :=
    (card_union_le _ _).trans (Nat.add_le_add hs.le card_image_le)
  refine le_trans (rank_of_moments V C ?_) hC
  intro f supp m hm hzero
  have zero (p) (h : p ∈ B) := hzero p (mem_union_left _ h)
  have free (r) (hr : r ∈ R) (hn : m r.1 ≠ 0) : r ∉ D :=
    fun hd => hn (hzero _ (mem_union_right _ (mem_image_of_mem _ hd)))
  obtain ⟨ha,d,hd,neg⟩ := matched V A B P T Q f m hm zero small meet table hp hi hdis htr
    (fun r hr hn hw => free r (hqr r hr).1 hn
      (mem_filter.mpr ⟨(hqr r hr).1,Or.inl ⟨(hqr r hr).2,hw⟩⟩))
  have gl := large_rows V A T G R Q f m hm supp ha d hd neg
    (fun r hr hn he => free r hr hn (mem_filter.mpr ⟨hr,Or.inr he⟩))
    ups rows lg right coarse
  have large (p) (h : p ∈ G) : m p = 0 := by
    rw [hm]
    apply sum_eq_zero
    intro x hx
    split
    · rename_i hg
      by_cases h' : x ∈ A
      · exact gl x (ups p h x h' hg)
      · exact ha x hx h'
    · rfl
  have hz (p) (h : p ∈ K) (hn : p ∉ F) : m p = 0 := by
    rcases hk2 p h hn with hb | ht
    · exact zero p hb
    by_contra he
    obtain ⟨r,hr,_,hr'⟩ := neg p ht he
    exact hr' (large r.1 (lg r hr).1)
  have support (x) (h : x ∉ K) : f x = 0 := by
    by_cases h' : x ∈ V
    · by_cases hx : x ∈ A
      · exact gl x (Classical.byContradiction fun he => h ((hk x hx).mp he))
      · exact ha x h' hx
    · exact supp x h'
  have hm' (p) : m p = ∑ x ∈ K, if x &&& p = p then f x else 0 := by
    rw [hm]
    refine (sum_subset (s₂ := V ∪ K) subset_union_left ?_).trans
      (sum_subset subset_union_right ?_).symm
    · intro x _ hx
      simp [supp x hx]
    · intro x _ hx
      simp [support x hx]
  intro x
  by_cases hx : x ∈ K
  · exact res f m supp avoid single meet hm' hz x hx
  · exact support x hx

/-- Digit extraction when no coefficient reaches the radix. -/
private lemma byte (n : ℕ) (f : ℕ → ℕ) (h : ∀ x < n, f x < 256)
    (x : ℕ) (hx : x < n) :
    (∑ i ∈ range n, f i * 256^i) / 256^x % 256 = f x := by
  induction n generalizing f x with
  | zero => omega
  | succ n ih =>
    have e : (∑ i ∈ range (n+1), f i * 256^i) =
        f 0 + 256 * ∑ i ∈ range n, f (i+1) * 256^i := by
      rw [sum_range_succ',add_comm,mul_sum,pow_zero,mul_one]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [e]
    have h0 := h 0 (by omega)
    cases x with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ x =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun i => f (i+1)) (fun i hi => h _ (by omega)) _ (by omega)

/-- An incidence column in all rows at once, in base 256. Each unforced bit
contributes an independent choice to the product. -/
private lemma column (n p : ℕ) (hp : p < 2^n) :
    (∏ i ∈ range n, if p.testBit i then (256:ℕ)^(2^i) else 1 + 256^(2^i)) =
    ∑ x ∈ range (2^n), if x &&& p = p then 256^x else 0 := by
  induction n generalizing p with
  | zero =>
    have : p = 0 := by simpa using hp
    simp [this]
  | succ n ih =>
    rw [prod_range_succ,pow_succ,mul_two,sum_range_add]
    rw [pow_succ,mul_two] at hp
    have low (a x : ℕ) (ha : a < 2^n) (hx : x < 2^n) :
        (2^n + x) &&& a = x &&& a := by
      rw [add_comm,← Nat.or_two_pow_eq_add_of_lt hx,Nat.and_comm,Nat.and_or_distrib_left,
        Nat.and_two_pow,Nat.testBit_eq_false_of_lt ha]
      simp [Nat.and_comm]
    by_cases h : p < 2^n
    · rw [ih p h,Nat.testBit_eq_false_of_lt h,if_neg (by decide : ¬(false = true)),
        mul_add,mul_one,sum_mul]
      congr 1
      apply sum_congr rfl
      intro x hx
      rw [low p x h (mem_range.mp hx),add_comm,pow_add]
      split <;> simp
    obtain ⟨a,ha,rfl⟩ : ∃ a < 2^n, p = 2^n + a := ⟨p-2^n,by omega,by omega⟩
    have pr : (∏ i ∈ range n, if (2^n + a).testBit i then (256:ℕ)^(2^i) else 1 + 256^(2^i)) =
        ∏ i ∈ range n, if a.testBit i then (256:ℕ)^(2^i) else 1 + 256^(2^i) := by
      apply prod_congr rfl
      intro i hi
      rw [Nat.testBit_two_pow_add_gt (mem_range.mp hi)]
    rw [pr,ih a ha,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt ha,
      if_pos (by decide : (!false) = true),sum_eq_zero (s := range (2^n))
        (f := fun x => if x &&& (2^n+a) = 2^n+a then 256^x else 0) (by
          intro x hx
          exact if_neg (ne_of_lt (Nat.and_le_left.trans_lt
            ((mem_range.mp hx).trans_le (Nat.le_add_right _ _))))),zero_add,sum_mul]
    apply sum_congr rfl
    intro x hx
    have h1 := mem_range.mp hx
    have h2 : (2^n+x) &&& (2^n+a) = 2^n + (x &&& a) := by
      rw [add_comm _ a,← Nat.or_two_pow_eq_add_of_lt ha,Nat.and_or_distrib_left,
        low a x ha h1,Nat.and_two_pow,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt h1]
      simp [Nat.or_two_pow_eq_add_of_lt (Nat.and_le_left.trans_lt h1 : x &&& a < 2^n),add_comm]
    simp only [h2,Nat.add_right_inj,pow_add]
    split <;> simp [mul_comm]

private lemma packed_columns (D : Finset ℕ) (h : ∀ p ∈ D, p < 8192) :
    (∑ p ∈ D, ∏ i ∈ range 13, if p.testBit i then (256:ℕ)^(2^i) else 1 + 256^(2^i)) =
    ∑ x ∈ range 8192, (D.filter fun p => x &&& p = p).card * 256^x := by
  calc
    _ = ∑ p ∈ D, ∑ x ∈ range 8192, if x &&& p = p then 256^x else 0 :=
      sum_congr rfl fun p hp => column 13 p (h p hp)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,sum_const,smul_eq_mul]

private lemma band (x y z : ℕ) :
    (x &&& y) / 256^z % 256 = x / 256^z % 256 &&& (y / 256^z % 256) := by
  rw [show (256:ℕ) = 2^8 by decide, ← pow_mul]
  simp only [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

private lemma packed_bound (A B P T : Finset ℕ)
    (ha : ∀ p ∈ A, p < 8192) (hb : ∀ p ∈ B, p < 8192)
    (hp : ∀ p ∈ P, p < 8192) (ht : ∀ p ∈ T, p < 8192)
    (hbp : B.card + P.card < 128) (htt : T.card < 128)
    (test : let w (D : Finset ℕ) := ∑ p ∈ D,
                ∏ i ∈ range 13, if p.testBit i then (256:ℕ)^(2^i) else 1 + 256^(2^i)
            let ones := ∏ i ∈ range 13, (1 + (256:ℕ)^(2^i))
            let mask := 128 * ones
            let val (c : ℕ) := c * ones + (w B + w P) - w T
            (val 128 &&& mask = mask) ∧
              (val 127 &&& mask = mask - ∑ p ∈ A, 128 * 256^p)) :
    ∀ z < 8192,
      let a := (B.filter fun p => z &&& p = p).card + (P.filter fun p => z &&& p = p).card
      let b := (T.filter fun p => z &&& p = p).card
      (a = b ∧ z ∈ A) ∨ (b < a ∧ z ∉ A) := by
  let ones := ∏ i ∈ range 13, (1 + (256:ℕ)^(2^i))
  let coeff (D : Finset ℕ) (x : ℕ) := (D.filter fun p => x &&& p = p).card
  let w (D : Finset ℕ) := ∑ p ∈ D,
    ∏ i ∈ range 13, if p.testBit i then (256:ℕ)^(2^i) else 1 + 256^(2^i)
  let val (c : ℕ) := c * ones + (w B + w P) - w T
  have ho (c : ℕ) : c * ones = ∑ x ∈ range 8192, c * 256^x := by
    have h := column 13 0 (by decide)
    simp only [Nat.zero_testBit, Bool.false_eq_true, if_false, Nat.and_zero, if_true] at h
    unfold ones
    rw [h,mul_sum,show (2:ℕ)^13 = 8192 by decide]
  have hm (c : ℕ) (hc : 127 ≤ c) (hc' : c ≤ 128) : val c =
      ∑ x ∈ range 8192, (c + (coeff B x + coeff P x) - coeff T x) * 256^x := by
    unfold val w
    rw [ho,packed_columns B hb,packed_columns P hp,packed_columns T ht,
      ← sum_add_distrib,← sum_add_distrib]
    symm
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have hle : coeff T x ≤ c + (coeff B x + coeff P x) :=
      le_trans (card_filter_le _ _) (by omega : T.card ≤ _)
    rw [← add_mul, Nat.sub_add_cancel hle]
    simp only [add_mul,coeff]
  have ho' : 128 * ones - ∑ p ∈ A, 128 * 256^p =
      ∑ p ∈ range 8192, (if p ∈ A then 0 else 128) * 256^p := by
    have hs : A ⊆ range 8192 := fun x hx => mem_range.mpr (ha x hx)
    rw [ho, ← sum_sdiff hs (f := fun x => 128 * 256^x),Nat.add_sub_cancel]
    simp only [sdiff_eq_filter,sum_filter]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp
  intro z hz
  have h1 : (128 * ones) / 256^z % 256 = 128 := by
    rw [ho]; exact byte _ (fun _ => 128) (by intro i _; decide) z hz
  have h2 : (128 * ones - ∑ p ∈ A, 128 * 256^p) / 256^z % 256 =
      (if z ∈ A then 0 else 128) := by
    rw [ho']; exact byte _ (fun p => if p ∈ A then 0 else 128)
      (by intro i _; split <;> decide) z hz
  have h3 (c : ℕ) (hc : 127 ≤ c) (hc' : c ≤ 128) :
      val c / 256^z % 256 = c + (coeff B z + coeff P z) - coeff T z := by
    rw [hm c hc hc']
    apply byte _ (fun i => c + (coeff B i + coeff P i) - coeff T i) _ z hz
    intro i _
    have hh (D : Finset ℕ) : coeff D i ≤ D.card := card_filter_le _ _
    have := Nat.add_le_add (hh B) (hh P)
    omega
  have t1 : val 128 &&& (128 * ones) = 128 * ones := test.1
  have t2 : val 127 &&& (128 * ones) = 128 * ones - ∑ p ∈ A, 128 * 256^p := test.2
  have a := congrArg (fun n => n / 256^z % 256) t1
  have b := congrArg (fun n => n / 256^z % 256) t2
  rw [band,h1,h3 128 (by decide) (by decide)] at a
  rw [band,h1,h2,h3 127 (by decide) (by decide)] at b
  change (coeff B z + coeff P z = coeff T z ∧ z ∈ A) ∨
      (coeff T z < coeff B z + coeff P z ∧ z ∉ A)
  have hh (D : Finset ℕ) : coeff D z ≤ D.card := card_filter_le _ _
  have := Nat.add_le_add (hh B) (hh P)
  have hits (n : ℕ) (hn : n < 256) : (n &&& 128 = 128 ↔ 128 ≤ n) ∧
      (n &&& 128 = 0 ↔ n < 128) := by
    change (n &&& 2^7 = 128 ↔ 128 ≤ n) ∧ (n &&& 2^7 = 0 ↔ n < 128)
    rw [Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
    norm_num
    by_cases hn' : n / 128 % 2 = 1 <;> simp [hn'] <;> omega
  have j := (hits _ (by omega : 128 + (coeff B z + coeff P z) - coeff T z < 256)).1.mp a
  by_cases hz' : z ∈ A
  · rw [if_pos hz'] at b
    have k := (hits _ (by omega : 127 + (coeff B z + coeff P z) - coeff T z < 256)).2.mp b
    exact Or.inl ⟨by omega, hz'⟩
  · rw [if_neg hz'] at b
    have k := (hits _ (by omega : 127 + (coeff B z + coeff P z) - coeff T z < 256)).1.mp b
    exact Or.inr ⟨by omega,hz'⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma diagonal_counts :
    let A := ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,63,64,65,66,68,72,73,80,84,85,96,112,120,124,126,127,128,129,130,132,136,144,146,160,168,170,192,224,240,248,252,254,255,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,504,508,510,511,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1008,1016,1020,1022,1023,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1365,1536,1792,1920,1984,2016,2032,2040,2044,2046,2047,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,2730,3072,3584,3840,3968,4032,4064,4080,4088,4092,4094,4095,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,5460,5461,6144,7168,7680,7936,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset
    let B := ([0,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768,1025,1026,1028,1032,1040,1056,1088,1152,1280,1536,2049,2050,2052,2056,2064,2080,2112,2176,2304,2560,3072,4097,4098,4100,4104,4112,4128,4160,4224,4352,4608,5120,6144] : List ℕ).toFinset
    let P := ([127,254,508,1016,2032,2047,4064,4094,5461,8128,8188] : List ℕ).toFinset
    let T := ([1,2,4,7,8,14,15,16,21,28,30,32,42,56,60,63,64,73,84,85,112,120,126,128,146,168,170,224,240,252,255,256,273,292,336,340,448,480,504,510,512,546,584,585,672,680,896,960,1008,1020,1024,1057,1092,1168,1170,1344,1360,1365,1792,1920,2016,2040,2048,2114,2184,2336,2340,2688,2720,2730,3584,3840,4032,4080,4095,4096,4161,4228,4368,4369,4672,4680,5376,5440,5460,7168,7680,8064,8160,8190] : List ℕ).toFinset
    ∀ z < 8192,
      let a := (B.filter fun p => z &&& p = p).card + (P.filter fun p => z &&& p = p).card
      let b := (T.filter fun p => z &&& p = p).card
      (a = b ∧ z ∈ A) ∨ (b < a ∧ z ∉ A) := by
  exact packed_bound _ _ _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Once the large rows are removed, only the fifteen moments of length five
can survive. Each of their inverse columns has four plus and four minus entries. -/
private lemma inverse_five (K : Finset ℕ) (D : Finset (ℕ × Finset ℕ × Finset ℕ))
    (f m : ℕ → ℚ)
    (hm : ∀ p, m p = ∑ x ∈ K, if x &&& p = p then f x else 0)
    (hz : ∀ p ∈ K, p ∉ D.image Prod.fst → m p = 0)
    (di : ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 → a = b)
    (ds : ∀ a ∈ D, a.2.1 ⊆ K ∧ a.2.2 ⊆ K)
    (dv : ∀ p ∈ K, ∀ a ∈ D,
      (a.2.1.filter fun x => x &&& p = p).card =
      (a.2.2.filter fun x => x &&& p = p).card + if a.1 = p then 1 else 0) :
    ∀ x ∈ K, f x = (∑ a ∈ D, if x ∈ a.2.1 then m a.1 else 0) -
      ∑ a ∈ D, if x ∈ a.2.2 then m a.1 else 0 := by
  let g (x : ℕ) := (∑ a ∈ D, if x ∈ a.2.1 then m a.1 else 0) -
    ∑ a ∈ D, if x ∈ a.2.2 then m a.1 else 0
  have ker (p) (hp : p ∈ K) : ∑ x ∈ K, (if x &&& p = p then f x - g x else 0) = 0 := by
    let J := K.filter fun x => x &&& p = p
    have ef : ∑ x ∈ J, f x = m p := by unfold J; rw [sum_filter,hm]
    rw [← sum_filter,sum_sub_distrib,ef,sub_eq_zero]
    change m p = ∑ x ∈ J, g x
    unfold g
    rw [sum_sub_distrib,sum_comm, sum_comm (s := J), ← sum_sub_distrib]
    have aux (c : Finset ℕ) (z : ℚ) (hc : c ⊆ K) :
        (∑ x ∈ J, if x ∈ c then z else 0) =
          ((c.filter fun x => x &&& p = p).card : ℚ) * z := by
      unfold J
      have e : ((K.filter fun x => x &&& p = p).filter fun x => x ∈ c) =
          c.filter fun x => x &&& p = p := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hc h.1,h.2⟩,h.1⟩⟩
      rw [← sum_filter,e,sum_const,nsmul_eq_mul]
    calc
      _ = ∑ a ∈ D, if a.1 = p then m a.1 else 0 := by
        rw [← sum_image (g := Prod.fst) (f := fun z => if z = p then m z else 0)
          (show Set.InjOn Prod.fst ↑D from fun a ha b hb => di a ha b hb),sum_ite_eq']
        split
        · rfl
        · exact hz p hp (by assumption)
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        rw [aux _ _ (ds a ha).1,aux _ _ (ds a ha).2,dv p hp a ha]
        split <;> push_cast <;> ring
  intro x hx
  change f x = g x
  by_contra h
  obtain ⟨p,hp,hmax⟩ := exists_max_image (K.filter fun t => f t ≠ g t) id
    ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  obtain ⟨hpk,hn⟩ := mem_filter.mp hp
  have eq := ker p hpk
  rw [sum_eq_single_of_mem p hpk,Nat.and_self,if_pos rfl] at eq
  · exact hn (sub_eq_zero.mp eq)
  intro y hy hne
  split
  · rename_i e
    apply sub_eq_zero.mpr
    by_contra h'
    exact hne (le_antisymm (hmax y (mem_filter.mpr ⟨hy,h'⟩))
      ((le_of_eq e.symm).trans Nat.and_le_left))
  · rfl

private lemma missing_row (V A : Finset ℕ)
    (meet : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x &&& y ∈ A)
    (avoid : ∀ c ∈ ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096] : List ℕ).toFinset, ∃ x ∈ V, x &&& c = 0)
    (empty : 0 ∉ A) (f : ℕ → ℚ) (supp : ∀ x, x ∉ V → f x = 0)
    (p l r u c : ℕ) (hc : c ∈ ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096] : List ℕ).toFinset)
    (nz : l ≠ 0 ∧ r ≠ 0 ∧ u ≠ 0) (sub : p &&& l = l ∧ p &&& r = r ∧ p &&& u = u ∧ p &&& c = c)
    (test : ∀ t ∈ A, t &&& p = t → t &&& c = 0 → t &&& l = 0 ∨ t &&& r = 0 ∨ t &&& u = 0) :
    f p = 0 ∨ f l = 0 ∨ f r = 0 ∨ f u = 0 := by
  obtain ⟨x,hx,he⟩ := avoid c hc
  by_contra! hn
  have hit (t) (ht : p &&& t = t) (h : f t ≠ 0) (nz : t ≠ 0) : x &&& p &&& t ≠ 0 := by
    have hv : t ∈ V := Classical.byContradiction fun e => h (supp _ e)
    rw [Nat.and_assoc,ht]
    intro hz
    by_cases et : x = t
    · rw [et,Nat.and_self] at hz
      exact nz hz
    · exact empty (hz ▸ meet x hx t hv et)
  have hp : p ∈ V := Classical.byContradiction fun h => hn.1 (supp p h)
  have ne : x ≠ p := by
    intro e
    rw [e,sub.2.2.2] at he
    exact (by decide : 0 ∉ ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096] : List ℕ).toFinset) (he ▸ hc)
  have e := test _ (meet x hx p hp ne) (by rw [Nat.and_assoc,Nat.and_self])
    (by rw [Nat.and_assoc,sub.2.2.2,he])
  exact hit u sub.2.2.1 hn.2.2.2 nz.2.2 ((e.resolve_left (hit l sub.1 hn.2.1 nz.1)).resolve_left
    (hit r sub.2.1 hn.2.2.1 nz.2.1))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private lemma residual (V : Finset ℕ) (f m : ℕ → ℚ)
    (supp : ∀ x, x ∉ V → f x = 0)
    (avoid : ∀ c ∈ ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096] : List ℕ).toFinset, ∃ x ∈ V, x &&& c = 0)
    (single : ∀ c ∈ ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096] : List ℕ).toFinset, c ∉ V)
    (meet : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x &&& y ∈ ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,63,64,65,66,68,72,73,80,84,85,96,112,120,124,126,127,128,129,130,132,136,144,146,160,168,170,192,224,240,248,252,254,255,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,504,508,510,511,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1008,1016,1020,1022,1023,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1365,1536,1792,1920,1984,2016,2032,2040,2044,2046,2047,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,2730,3072,3584,3840,3968,4032,4064,4080,4088,4092,4094,4095,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,5460,5461,6144,7168,7680,7936,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset)
    (hm : ∀ p, m p = ∑ x ∈ ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,64,65,66,68,72,73,80,84,85,96,112,120,124,128,129,130,132,136,144,146,160,168,170,192,224,240,248,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1536,1792,1920,1984,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,3072,3584,3840,3968,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,6144,7168,7680,7936] : List ℕ).toFinset, if x &&& p = p then f x else 0)
    (hz : ∀ p ∈ ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,64,65,66,68,72,73,80,84,85,96,112,120,124,128,129,130,132,136,144,146,160,168,170,192,224,240,248,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1536,1792,1920,1984,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,3072,3584,3840,3968,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,6144,7168,7680,7936] : List ℕ).toFinset, p ∉ ([31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936] : List ℕ).toFinset → m p = 0) : ∀ p ∈ ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,64,65,66,68,72,73,80,84,85,96,112,120,124,128,129,130,132,136,144,146,160,168,170,192,224,240,248,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1536,1792,1920,1984,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,3072,3584,3840,3968,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,6144,7168,7680,7936] : List ℕ).toFinset, f p = 0 := by
  let D := ([(31,{31,5,20,14},{30,15,21,4}),
      (62,{62,10,40,28},{60,30,42,8}),
      (124,{124,20,80,56},{120,60,84,16}),
      (248,{248,40,160,112},{240,120,168,32}),
      (341,{341,17,272,84},{340,85,273,16}),
      (496,{496,80,320,224},{480,240,336,64}),
      (682,{682,34,544,168},{680,170,546,32}),
      (992,{992,160,640,448},{960,480,672,128}),
      (1364,{1364,68,1088,336},{1360,340,1092,64}),
      (1984,{1984,320,1280,896},{1920,960,1344,256}),
      (2728,{2728,136,2176,672},{2720,680,2184,128}),
      (3968,{3968,640,2560,1792},{3840,1920,2688,512}),
      (4681,{4681,65,4160,584},{4680,585,4161,64}),
      (5456,{5456,272,4352,1344},{5440,1360,4368,256}),
      (7936,{7936,1280,5120,3584},{7680,3840,5376,1024})] : List (ℕ × Finset ℕ × Finset ℕ)).toFinset
  have hF : D.image Prod.fst = ([31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936] : List ℕ).toFinset := by decide +kernel
  have iv := inverse_five _ D f m hm (by rwa [hF]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e4 : f 4 = (0) - (m 31) := by
    rw [iv 4 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 4 ∈ a.2.1) = {} by decide +kernel,
      show (D.filter fun a => 4 ∈ a.2.2) = {(31,{31,5,20,14},{30,15,21,4})} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e8 : f 8 = (0) - (m 62) := by
    rw [iv 8 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 8 ∈ a.2.1) = {} by decide +kernel,
      show (D.filter fun a => 8 ∈ a.2.2) = {(62,{62,10,40,28},{60,30,42,8})} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e512 : f 512 = (0) - (m 3968) := by
    rw [iv 512 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 512 ∈ a.2.1) = {} by decide +kernel,
      show (D.filter fun a => 512 ∈ a.2.2) = {(3968,{3968,640,2560,1792},{3840,1920,2688,512})} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e1024 : f 1024 = (0) - (m 7936) := by
    rw [iv 1024 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 1024 ∈ a.2.1) = {} by decide +kernel,
      show (D.filter fun a => 1024 ∈ a.2.2) = {(7936,{7936,1280,5120,3584},{7680,3840,5376,1024})} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e4681 : f 4681 = (m 4681) - (0) := by
    rw [iv 4681 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 4681 ∈ a.2.1) = {(4681,{4681,65,4160,584},{4680,585,4161,64})} by decide +kernel,
      show (D.filter fun a => 4681 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e65 : f 65 = (m 4681) - (0) := by
    rw [iv 65 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 65 ∈ a.2.1) = {(4681,{4681,65,4160,584},{4680,585,4161,64})} by decide +kernel,
      show (D.filter fun a => 65 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e4160 : f 4160 = (m 4681) - (0) := by
    rw [iv 4160 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 4160 ∈ a.2.1) = {(4681,{4681,65,4160,584},{4680,585,4161,64})} by decide +kernel,
      show (D.filter fun a => 4160 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e584 : f 584 = (m 4681) - (0) := by
    rw [iv 584 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 584 ∈ a.2.1) = {(4681,{4681,65,4160,584},{4680,585,4161,64})} by decide +kernel,
      show (D.filter fun a => 584 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e682 : f 682 = (m 682) - (0) := by
    rw [iv 682 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 682 ∈ a.2.1) = {(682,{682,34,544,168},{680,170,546,32})} by decide +kernel,
      show (D.filter fun a => 682 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e34 : f 34 = (m 682) - (0) := by
    rw [iv 34 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 34 ∈ a.2.1) = {(682,{682,34,544,168},{680,170,546,32})} by decide +kernel,
      show (D.filter fun a => 34 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e544 : f 544 = (m 682) - (0) := by
    rw [iv 544 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 544 ∈ a.2.1) = {(682,{682,34,544,168},{680,170,546,32})} by decide +kernel,
      show (D.filter fun a => 544 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e168 : f 168 = (m 682) - (m 248) := by
    rw [iv 168 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 168 ∈ a.2.1) = {(682,{682,34,544,168},{680,170,546,32})} by decide +kernel,
      show (D.filter fun a => 168 ∈ a.2.2) = {(248,{248,40,160,112},{240,120,168,32})} by decide +kernel]
    simp (disch := decide) only [sum_singleton] <;> ring
  have e32 : f 32 = (0) - (m 248 + m 682) := by
    rw [iv 32 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 32 ∈ a.2.1) = {} by decide +kernel,
      show (D.filter fun a => 32 ∈ a.2.2) = {(248,{248,40,160,112},{240,120,168,32}),(682,{682,34,544,168},{680,170,546,32})} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton, sum_insert] <;> ring
  have e1364 : f 1364 = (m 1364) - (0) := by
    rw [iv 1364 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 1364 ∈ a.2.1) = {(1364,{1364,68,1088,336},{1360,340,1092,64})} by decide +kernel,
      show (D.filter fun a => 1364 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e68 : f 68 = (m 1364) - (0) := by
    rw [iv 68 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 68 ∈ a.2.1) = {(1364,{1364,68,1088,336},{1360,340,1092,64})} by decide +kernel,
      show (D.filter fun a => 68 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e1088 : f 1088 = (m 1364) - (0) := by
    rw [iv 1088 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 1088 ∈ a.2.1) = {(1364,{1364,68,1088,336},{1360,340,1092,64})} by decide +kernel,
      show (D.filter fun a => 1088 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e336 : f 336 = (m 1364) - (m 496) := by
    rw [iv 336 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 336 ∈ a.2.1) = {(1364,{1364,68,1088,336},{1360,340,1092,64})} by decide +kernel,
      show (D.filter fun a => 336 ∈ a.2.2) = {(496,{496,80,320,224},{480,240,336,64})} by decide +kernel]
    simp (disch := decide) only [sum_singleton] <;> ring
  have e64 : f 64 = (0) - (m 496 + m 1364 + m 4681) := by
    rw [iv 64 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 64 ∈ a.2.1) = {} by decide +kernel,
      show (D.filter fun a => 64 ∈ a.2.2) = {(496,{496,80,320,224},{480,240,336,64}),(1364,{1364,68,1088,336},{1360,340,1092,64}),(4681,{4681,65,4160,584},{4680,585,4161,64})} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton, sum_insert] <;> ring
  have e2728 : f 2728 = (m 2728) - (0) := by
    rw [iv 2728 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 2728 ∈ a.2.1) = {(2728,{2728,136,2176,672},{2720,680,2184,128})} by decide +kernel,
      show (D.filter fun a => 2728 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e136 : f 136 = (m 2728) - (0) := by
    rw [iv 136 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 136 ∈ a.2.1) = {(2728,{2728,136,2176,672},{2720,680,2184,128})} by decide +kernel,
      show (D.filter fun a => 136 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e2176 : f 2176 = (m 2728) - (0) := by
    rw [iv 2176 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 2176 ∈ a.2.1) = {(2728,{2728,136,2176,672},{2720,680,2184,128})} by decide +kernel,
      show (D.filter fun a => 2176 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e672 : f 672 = (m 2728) - (m 992) := by
    rw [iv 672 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 672 ∈ a.2.1) = {(2728,{2728,136,2176,672},{2720,680,2184,128})} by decide +kernel,
      show (D.filter fun a => 672 ∈ a.2.2) = {(992,{992,160,640,448},{960,480,672,128})} by decide +kernel]
    simp (disch := decide) only [sum_singleton] <;> ring
  have e128 : f 128 = (0) - (m 992 + m 2728) := by
    rw [iv 128 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 128 ∈ a.2.1) = {} by decide +kernel,
      show (D.filter fun a => 128 ∈ a.2.2) = {(992,{992,160,640,448},{960,480,672,128}),(2728,{2728,136,2176,672},{2720,680,2184,128})} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton, sum_insert] <;> ring
  have e124 : f 124 = (m 124) - (0) := by
    rw [iv 124 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 124 ∈ a.2.1) = {(124,{124,20,80,56},{120,60,84,16})} by decide +kernel,
      show (D.filter fun a => 124 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e20 : f 20 = (m 31 + m 124) - (0) := by
    rw [iv 20 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 20 ∈ a.2.1) = {(31,{31,5,20,14},{30,15,21,4}),(124,{124,20,80,56},{120,60,84,16})} by decide +kernel,
      show (D.filter fun a => 20 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton, sum_insert] <;> ring
  have e80 : f 80 = (m 124 + m 496) - (0) := by
    rw [iv 80 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 80 ∈ a.2.1) = {(124,{124,20,80,56},{120,60,84,16}),(496,{496,80,320,224},{480,240,336,64})} by decide +kernel,
      show (D.filter fun a => 80 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton, sum_insert] <;> ring
  have e56 : f 56 = (m 124) - (0) := by
    rw [iv 56 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 56 ∈ a.2.1) = {(124,{124,20,80,56},{120,60,84,16})} by decide +kernel,
      show (D.filter fun a => 56 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e16 : f 16 = (0) - (m 124 + m 341) := by
    rw [iv 16 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 16 ∈ a.2.1) = {} by decide +kernel,
      show (D.filter fun a => 16 ∈ a.2.2) = {(124,{124,20,80,56},{120,60,84,16}),(341,{341,17,272,84},{340,85,273,16})} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton, sum_insert] <;> ring
  have e1984 : f 1984 = (m 1984) - (0) := by
    rw [iv 1984 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 1984 ∈ a.2.1) = {(1984,{1984,320,1280,896},{1920,960,1344,256})} by decide +kernel,
      show (D.filter fun a => 1984 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e320 : f 320 = (m 496 + m 1984) - (0) := by
    rw [iv 320 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 320 ∈ a.2.1) = {(496,{496,80,320,224},{480,240,336,64}),(1984,{1984,320,1280,896},{1920,960,1344,256})} by decide +kernel,
      show (D.filter fun a => 320 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton, sum_insert] <;> ring
  have e1280 : f 1280 = (m 1984 + m 7936) - (0) := by
    rw [iv 1280 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 1280 ∈ a.2.1) = {(1984,{1984,320,1280,896},{1920,960,1344,256}),(7936,{7936,1280,5120,3584},{7680,3840,5376,1024})} by decide +kernel,
      show (D.filter fun a => 1280 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton, sum_insert] <;> ring
  have e896 : f 896 = (m 1984) - (0) := by
    rw [iv 896 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 896 ∈ a.2.1) = {(1984,{1984,320,1280,896},{1920,960,1344,256})} by decide +kernel,
      show (D.filter fun a => 896 ∈ a.2.2) = {} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton] <;> ring
  have e256 : f 256 = (0) - (m 1984 + m 5456) := by
    rw [iv 256 (by decide),← sum_filter, ← sum_filter,
      show (D.filter fun a => 256 ∈ a.2.1) = {} by decide +kernel,
      show (D.filter fun a => 256 ∈ a.2.2) = {(1984,{1984,320,1280,896},{1920,960,1344,256}),(5456,{5456,272,4352,1344},{5440,1360,4368,256})} by decide +kernel]
    simp (disch := decide) only [sum_empty, sum_singleton, sum_insert] <;> ring
  have s4 : f 4 = 0 := supp _ (single _ (by decide))
  have s8 : f 8 = 0 := supp _ (single _ (by decide))
  have s512 : f 512 = 0 := supp _ (single _ (by decide))
  have s1024 : f 1024 = 0 := supp _ (single _ (by decide))
  have s32 : f 32 = 0 := supp _ (single _ (by decide))
  have s64 : f 64 = 0 := supp _ (single _ (by decide))
  have s128 : f 128 = 0 := supp _ (single _ (by decide))
  have s16 : f 16 = 0 := supp _ (single _ (by decide))
  have s256 : f 256 = 0 := supp _ (single _ (by decide))
  have z31 : m 31 = 0 := by linarith only [e4,s4]
  have z62 : m 62 = 0 := by linarith only [e8,s8]
  have z3968 : m 3968 = 0 := by linarith only [e512,s512]
  have z7936 : m 7936 = 0 := by linarith only [e1024,s1024]
  have z4681 : m 4681 = 0 := by
    rcases missing_row V _ meet avoid (by decide) f supp 4681 65 4160 584 64
      (by decide) (by decide) (by decide) (by decide +kernel) with h | h | h | h
    · linarith only [h,e4681]
    · linarith only [h,e65]
    · linarith only [h,e4160]
    · linarith only [h,e584]
  have z682 : m 682 = 0 := by
    rcases missing_row V _ meet avoid (by decide) f supp 682 34 544 168 32
      (by decide) (by decide) (by decide) (by decide +kernel) with h | h | h | h
    · linarith only [h,e682]
    · linarith only [h,e34]
    · linarith only [h,e544]
    · linarith only [h,e168, e32, s32]
  have z248 : m 248 = 0 := by linarith only [e32,s32, z682]
  have z1364 : m 1364 = 0 := by
    rcases missing_row V _ meet avoid (by decide) f supp 1364 68 1088 336 64
      (by decide) (by decide) (by decide) (by decide +kernel) with h | h | h | h
    · linarith only [h,e1364]
    · linarith only [h,e68]
    · linarith only [h,e1088]
    · linarith only [h,e336, e64, s64, z4681]
  have z496 : m 496 = 0 := by linarith only [e64,s64, z1364, z4681]
  have z2728 : m 2728 = 0 := by
    rcases missing_row V _ meet avoid (by decide) f supp 2728 136 2176 672 128
      (by decide) (by decide) (by decide) (by decide +kernel) with h | h | h | h
    · linarith only [h,e2728]
    · linarith only [h,e136]
    · linarith only [h,e2176]
    · linarith only [h,e672, e128, s128]
  have z992 : m 992 = 0 := by linarith only [e128,s128, z2728]
  have z124 : m 124 = 0 := by
    rcases missing_row V _ meet avoid (by decide) f supp 124 20 80 56 16
      (by decide) (by decide) (by decide) (by decide +kernel) with h | h | h | h
    · linarith only [h,e124]
    · linarith only [h,e20, z31]
    · linarith only [h,e80, z496]
    · linarith only [h,e56]
  have z341 : m 341 = 0 := by linarith only [e16,s16, z124]
  have z1984 : m 1984 = 0 := by
    rcases missing_row V _ meet avoid (by decide) f supp 1984 320 1280 896 256
      (by decide) (by decide) (by decide) (by decide +kernel) with h | h | h | h
    · linarith only [h,e1984]
    · linarith only [h,e320, z496]
    · linarith only [h,e1280, z7936]
    · linarith only [h,e896]
  have z5456 : m 5456 = 0 := by linarith only [e256,s256, z1984]
  have vanish (a) (ha : a ∈ D) : m a.1 = 0 := by
    have hx : a.1 ∈ ([31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936] : List ℕ).toFinset := hF ▸ mem_image_of_mem Prod.fst ha
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> assumption
  intro p hp
  rw [iv p hp, sum_eq_zero (fun a ha => by rw [vanish a ha]; simp),
    sum_eq_zero (fun a ha => by rw [vanish a ha]; simp), sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private lemma specifications :
    let A := ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,63,64,65,66,68,72,73,80,84,85,96,112,120,124,126,127,128,129,130,132,136,144,146,160,168,170,192,224,240,248,252,254,255,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,504,508,510,511,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1008,1016,1020,1022,1023,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1365,1536,1792,1920,1984,2016,2032,2040,2044,2046,2047,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,2730,3072,3584,3840,3968,4032,4064,4080,4088,4092,4094,4095,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,5460,5461,6144,7168,7680,7936,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset
    let G := ([63,126,127,252,254,255,504,508,510,511,1008,1016,1020,1022,1023,1365,2016,2032,2040,2044,2046,2047,2730,4032,4064,4080,4088,4092,4094,4095,5460,5461,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset
    let P := ([127,254,508,1016,2032,2047,4064,4094,5461,8128,8188] : List ℕ).toFinset
    let R := ([(127,73,85,126),(254,146,170,252),(508,292,340,504),(1016,584,680,1008),(2032,1168,1360,2016),(2047,1057,1365,2047),(4064,2336,2720,4032),(4094,2114,2730,4094),(5461,4161,4369,5460),(8128,4672,5440,8064),(8188,4228,5460,8188),(511,273,341,510),(1022,546,682,1020),(1023,585,585,1023),(2044,1092,1364,2040),(2046,1170,1170,2046),(4088,2184,2728,4080),(4092,2340,2340,4092),(8176,4368,5456,8160),(8184,4680,4680,8184),(8191,8191,8191,8191)] : List (ℕ × ℕ × ℕ × ℕ)).toFinset
    let B := ([0,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768,1025,1026,1028,1032,1040,1056,1088,1152,1280,1536,2049,2050,2052,2056,2064,2080,2112,2176,2304,2560,3072,4097,4098,4100,4104,4112,4128,4160,4224,4352,4608,5120,6144] : List ℕ).toFinset
    let T := ([1,2,4,7,8,14,15,16,21,28,30,32,42,56,60,63,64,73,84,85,112,120,126,128,146,168,170,224,240,252,255,256,273,292,336,340,448,480,504,510,512,546,584,585,672,680,896,960,1008,1020,1024,1057,1092,1168,1170,1344,1360,1365,1792,1920,2016,2040,2048,2114,2184,2336,2340,2688,2720,2730,3584,3840,4032,4080,4095,4096,4161,4228,4368,4369,4672,4680,5376,5440,5460,7168,7680,8064,8160,8190] : List ℕ).toFinset
    let Q := ([(127,73,85,126),(254,146,170,252),(508,292,340,504),(1016,584,680,1008),(2032,1168,1360,2016),(2047,1057,1365,2047),(4064,2336,2720,4032),(4094,2114,2730,4094),(5461,4161,4369,5460),(8128,4672,5440,8064),(8188,4228,5460,8188)] : List (ℕ × ℕ × ℕ × ℕ)).toFinset
    let K := ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,64,65,66,68,72,73,80,84,85,96,112,120,124,128,129,130,132,136,144,146,160,168,170,192,224,240,248,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1536,1792,1920,1984,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,3072,3584,3840,3968,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,6144,7168,7680,7936] : List ℕ).toFinset
    (Q.image Prod.fst = P) ∧
    ( ∀ a ∈ Q, ∀ b ∈ Q, a.1 = b.1 → a = b) ∧
    (∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ ({a.2.1,a.2.2.1} : Finset ℕ),
      t ∈ ({b.2.1,b.2.2.1} : Finset ℕ) → a = b) ∧
    (∀ a ∈ Q, ∀ t ∈ ({a.2.1,a.2.2.1} : Finset ℕ), t ∈ T ∧ a.1 &&& t = t ∧
      ∀ b ∈ A, b &&& t = t → b &&& a.1 = a.1 ∨ b &&& a.1 = t) ∧
    (∀ p ∈ G, ∀ z ∈ A, z &&& p = p → z ∈ G) ∧
    (∀ p ∈ G, p ∈ T ∨ ∃ r ∈ R, r.1 = p) ∧
    (∀ q ∈ Q, q.1 ∈ G ∧ q.2.1 < q.1 ∧ q.2.2.1 < q.1) ∧
    (∀ r ∈ R, r.2.2.2 = r.1 ∨
      (r.2.2.2 ∈ G ∧ r.2.2.2 ∈ T ∧ r.1 &&& r.2.2.2 = r.2.2.2 ∧
        (∀ z ∈ G, z ≤ r.1 → z &&& r.2.2.2 = r.2.2.2 → z = r.2.2.2 ∨ z = r.1) ∧
        ∀ q ∈ Q, r.2.2.2 ∈ ({q.2.1,q.2.2.1} : Finset ℕ) → r.1 < q.1)) ∧
    (∀ r ∈ R, r.1 = r.2.1 ∨ ∀ u ∈ ({r.2.1,r.2.2.1} : Finset ℕ),
      ∃ t ∈ T, r.1 &&& t = t ∧
        (∀ b ∈ A, b &&& t = t → b &&& r.1 = r.1 ∨ b &&& r.1 = r.2.1 ∨ b &&& r.1 = r.2.2.1) ∧
        ∀ q ∈ Q, t ∈ ({q.2.1,q.2.2.1} : Finset ℕ) → q = r ∧ t ≠ u) ∧
    (∀ p ∈ A, p ∉ G ↔ p ∈ K) ∧
    (∀ p ∈ K, p ∉ ([31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936] : List ℕ).toFinset → p ∈ B ∨ p ∈ T) ∧
    (∀ r ∈ Q, r ∈ R ∧ r.1 ∈ P) ∧
    (B.card = 79) := by
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  refine ⟨by decide +kernel,?_⟩
  decide +kernel

private lemma extract (V A G P : Finset ℕ) (R : Finset (ℕ × ℕ × ℕ × ℕ))
    (h : 4 ≤ (R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ V, x &&& r.1 = t) ∨
      (r.1 ∈ V ∧ r.2.2.2 ∈ V ∧ ∃ x ∈ V, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))).card) :
    ∃ W ⊆ V, W.card ≤ 12 ∧ 4 ≤ (R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ W, x &&& r.1 = t) ∨
      (r.1 ∈ W ∧ r.2.2.2 ∈ W ∧ ∃ x ∈ W, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))).card := by
  let live (W : Finset ℕ) := fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ W, x &&& r.1 = t) ∨
      (r.1 ∈ W ∧ r.2.2.2 ∈ W ∧ ∃ x ∈ W, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1))
  obtain ⟨D,hD,hcard⟩ := exists_subset_card_eq h
  have get (r) (hr : r ∈ D) : ∃ W ⊆ V, W.card ≤ 3 ∧ ∀ X, W ⊆ X → live X r := by
    have hv : live V r := (mem_filter.mp (hD hr)).2
    rcases hv with ⟨hP,u⟩ | ⟨hp,hu,x,hx,ha,hg,he⟩
    · obtain ⟨x,hx,ex⟩ := u r.1 (by simp)
      obtain ⟨y,hy,ey⟩ := u r.2.1 (by simp)
      obtain ⟨z,hz,ez⟩ := u r.2.2.1 (by simp)
      refine ⟨{x,y,z},by simp [insert_subset_iff,hx,hy,hz],?_,?_⟩
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
      intro X hX
      refine Or.inl ⟨hP,?_⟩
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨x,hX (by simp),ex⟩
      · exact ⟨y,hX (by simp),ey⟩
      · exact ⟨z,hX (by simp),ez⟩
    · refine ⟨{r.1,r.2.2.2,x},by simp [insert_subset_iff,hp,hu,hx],?_,?_⟩
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
      intro X hX
      exact Or.inr ⟨hX (by simp),hX (by simp),x,hX (by simp),ha,hg,he⟩
  choose! w hw hsize hget using get
  refine ⟨D.biUnion w,biUnion_subset.mpr hw,?_,?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum hsize).trans ?_)
    simp [hcard]
  · rw [← hcard]
    exact card_le_card (show D ⊆ R.filter (live (D.biUnion w)) from fun r hr =>
      mem_filter.mpr ⟨(mem_filter.mp (hD hr)).1,hget r hr _ (subset_biUnion_of_mem w hr)⟩)

private lemma extension (V A G P : Finset ℕ) (R : Finset (ℕ × ℕ × ℕ × ℕ))
    (small : ∀ x ∈ V, x < 8192)
    (meet : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x &&& y ∈ A)
    (rank : V.card ≤ 79 + (R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ V, x &&& r.1 = t) ∨
      (r.1 ∈ V ∧ r.2.2.2 ∈ V ∧ ∃ x ∈ V, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))).card)
    (h₁ : ∀ W ∈ (range 8192).powerset,
      W.card ≤ 12 →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → x &&& y ∈ A) →
      let D := R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ W, x &&& r.1 = t) ∨
      (r.1 ∈ W ∧ r.2.2.2 ∈ W ∧ ∃ x ∈ W, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))
      4 ≤ D.card → 2 ≤ (D.filter fun r => r.1 ∈ P).card →
      let N := (range 8192 \ W).filter fun x => ∀ y ∈ W, x &&& y ∈ A
      ∀ X ∈ N.powersetCard (83 - W.card),
        ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x &&& y ∉ A) (h₂ : ∀ W ∈ (range 8192).powerset,
      W.card ≤ 12 →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → x &&& y ∈ A) →
      let D := R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ W, x &&& r.1 = t) ∨
      (r.1 ∈ W ∧ r.2.2.2 ∈ W ∧ ∃ x ∈ W, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))
      4 ≤ D.card → 3 ≤ (D.filter fun r => r.1 ∉ P).card →
      let N := (range 8192 \ W).filter fun x => ∀ y ∈ W, x &&& y ∈ A
      ∀ X ∈ N.powersetCard (83 - W.card),
        ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x &&& y ∉ A) : V.card ≤ 82 := by
  by_contra! big
  obtain ⟨W,hW,hsize,hD⟩ := extract V A G P R (by omega)
  have hw : W ∈ (range 8192).powerset := mem_powerset.mpr fun x hx => mem_range.mpr (small x (hW hx))
  have hw' (x) (hx : x ∈ W) (y) (hy : y ∈ W) := meet x (hW hx) y (hW hy)
  let N := (range 8192 \ W).filter fun x => ∀ y ∈ W, x &&& y ∈ A
  have sub : V \ W ⊆ N := by
    intro x hx
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (small x hv), hn⟩,
      fun y hy => meet x hv y (hW hy) (fun he => hn (he.symm ▸ hy))⟩
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq
    (show 83 - W.card ≤ (V \ W).card from by rw [card_sdiff_of_subset hW]; omega)
  have hn : X ∈ N.powersetCard (83-W.card) := mem_powersetCard.mpr ⟨hX.trans sub,hc⟩
  have poss : ¬ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x &&& y ∉ A := by
    rintro ⟨x,hx,y,hy,hne,he⟩
    exact he (meet x (mem_sdiff.mp (hX hx)).1 y (mem_sdiff.mp (hX hy)).1 hne)
  let D := R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ W, x &&& r.1 = t) ∨
      (r.1 ∈ W ∧ r.2.2.2 ∈ W ∧ ∃ x ∈ W, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))
  have hpart := card_filter_add_card_filter_not (s := D) (fun r => r.1 ∈ P)
  by_cases h : 2 ≤ (D.filter fun r => r.1 ∈ P).card
  · exact poss (h₁ W hw hsize hw' hD h X hn)
  · have hd' : 4 ≤ D.card := hD
    exact poss (h₂ W hw hsize hw' hD (show 3 ≤ (D.filter fun r => r.1 ∉ P).card by omega) X hn)

/- The mask convention and interval-to-progression argument are adapted from
arxiv-2607.23004.R1.H4.R2, FiniteInterval13.Pure. -/
private lemma bits (s : Finset ℕ) (i : ℕ) :
    (equivBitIndices.symm s).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  exact Iff.of_eq (congrArg (i ∈ ·) (equivBitIndices.apply_symm_apply s))

private lemma intersect (s t : Finset ℕ) :
    equivBitIndices.symm (s ∩ t) / 2 =
      equivBitIndices.symm s / 2 &&& (equivBitIndices.symm t / 2) := by
  have e : equivBitIndices.symm (s ∩ t) = equivBitIndices.symm s &&& equivBitIndices.symm t := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and,Bool.and_eq_true,bits,mem_inter]
  rw [e,show (2 : ℕ) = 2^1 by rfl,← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]

private lemma bounds {s : Finset ℕ} (hs : s ⊆ Icc 1 13) :
    equivBitIndices.symm s < 16384 ∧ equivBitIndices.symm s % 2 = 0 := by
  constructor
  · change (∑ x ∈ s, 2^x) < _
    have h : s ⊆ range 14 := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hs hx)).2)
    exact (sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (2:ℕ)^x) h (by simp)).trans_lt
      (by decide +kernel)
  · have z : 0 ∉ s := fun hx => (by decide : ¬ (1:ℕ) ≤ 0) (mem_Icc.mp (hs hx)).1
    have e := mt (bits s 0).mp z
    rw [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_true_eq] at e
    omega

private lemma lift_table (A : Finset ℕ)
    (check : ∀ a d k : Fin 14, 0<a.val ∧ 0<d.val ∧ 0<k.val ∧
      a.val+(k.val-1)*d.val ≤ 13 →
      equivBitIndices.symm ((range k.val).image (fun i => a.val+i*d.val)) / 2 ∈ A)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 13) (ap : IsAP S) :
    equivBitIndices.symm S / 2 ∈ A := by
  obtain ⟨a,d,k,hk,hd,rfl⟩ := ap
  have first : 1≤a ∧ a≤13 := mem_Icc.mp (hs (mem_image.mpr ⟨0,mem_range.mpr hk,by simp⟩))
  have last := (mem_Icc.mp (hs (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩))).2
  by_cases hk1 : k=1
  · subst k
    have tested := check ⟨a,by omega⟩ ⟨1,by omega⟩ ⟨1,by omega⟩
    simpa using tested ⟨first.1,Nat.zero_lt_one,Nat.zero_lt_one,by simpa using first.2⟩
  · have hd' : d ≤ (k-1)*d := Nat.le_mul_of_pos_left d (by omega)
    have hk' : k-1 ≤ (k-1)*d := Nat.le_mul_of_pos_right _ hd
    exact check ⟨a,by omega⟩ ⟨d,by omega⟩ ⟨k,by omega⟩ ⟨first.1,hd,hk,last⟩

private lemma masks (A S : Finset ℕ)
    (aps : ∀ U : Finset ℕ, U ⊆ Icc 1 13 → IsAP U → equivBitIndices.symm U / 2 ∈ A)
    (sg : ∀ c ∈ S, c ≠ 0 ∧ ∃ i ∈ Icc 1 13, c = equivBitIndices.symm {i} / 2)
    (empty : 0 ∉ A)
    (bound : ∀ V : Finset ℕ, (∀ x ∈ V, x < 8192) →
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → x &&& y ∈ A) →
      (∀ c ∈ S, ∃ x ∈ V, x &&& c = 0) → (∀ c ∈ S, c ∉ V) → V.card ≤ 82) :
    OMA.R_arxiv_2607_23004_R1_H4_R1.H2 := by
  intro U hU nonstar _
  let e (s : Finset ℕ) := equivBitIndices.symm s / 2
  let V := U.image e
  have sub (s) (hs : s ∈ U) := mem_powerset.mp (hU.1 hs)
  have eq : U.card = V.card := by
    symm
    apply card_image_of_injOn
    intro s hs t ht he
    apply equivBitIndices.symm.injective
    have h := bounds (sub s hs)
    have g := bounds (sub t ht)
    change equivBitIndices.symm s / 2 = equivBitIndices.symm t / 2 at he
    omega
  have small (x) (hx : x ∈ V) : x < 8192 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    have := bounds (sub s hs)
    unfold e
    omega
  have meet (x) (hx : x ∈ V) (y) (hy : y ∈ V) (hne : x ≠ y) : x &&& y ∈ A := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    unfold e
    rw [← intersect]
    exact aps _ (inter_subset_left.trans (sub s hs)) (hU.2 s hs t ht (mt (congrArg e) hne))
  have avoid (c) (hc : c ∈ S) : ∃ x ∈ V, x &&& c = 0 := by
    obtain ⟨_,i,_,rfl⟩ := sg c hc
    push Not at nonstar
    obtain ⟨s,hs,hsi⟩ := nonstar i
    refine ⟨e s,mem_image_of_mem _ hs,?_⟩
    unfold e
    rw [← intersect,inter_singleton_of_notMem hsi]
    rfl
  rw [eq]
  apply bound V small meet avoid
  intro c hc hv
  obtain ⟨x,hx,h⟩ := avoid c hc
  have ne : x ≠ c := by rintro rfl; rw [Nat.and_self] at h; exact (sg _ hc).1 h
  exact empty (h ▸ meet _ hx _ hv ne)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma generate_APs :
    ((range 13).biUnion fun a => (Icc 1 12).biUnion fun d =>
      (Icc 1 ((12-a)/d+1)).image fun k => ∑ i ∈ range k, (2:ℕ)^(a+i*d)) = ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,63,64,65,66,68,72,73,80,84,85,96,112,120,124,126,127,128,129,130,132,136,144,146,160,168,170,192,224,240,248,252,254,255,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,504,508,510,511,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1008,1016,1020,1022,1023,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1365,1536,1792,1920,1984,2016,2032,2040,2044,2046,2047,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,2730,3072,3584,3840,3968,4032,4064,4080,4088,4092,4094,4095,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,5460,5461,6144,7168,7680,7936,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset := by
  decide +kernel

/-- At least two of the live windows have length 7 or 11. Bound just the common
neighborhood of a witness clique of at most twelve masks. -/
def H1 : Prop :=
    let A := ((range 13).biUnion fun a => (Icc 1 12).biUnion fun d =>
      (Icc 1 ((12-a)/d+1)).image fun k => ∑ i ∈ range k, (2:ℕ)^(a+i*d))
    let G := ([63,126,127,252,254,255,504,508,510,511,1008,1016,1020,1022,1023,1365,2016,2032,2040,2044,2046,2047,2730,4032,4064,4080,4088,4092,4094,4095,5460,5461,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset
    let P := ([127,254,508,1016,2032,2047,4064,4094,5461,8128,8188] : List ℕ).toFinset
    let R := ([(127,73,85,126),(254,146,170,252),(508,292,340,504),(1016,584,680,1008),(2032,1168,1360,2016),(2047,1057,1365,2047),(4064,2336,2720,4032),(4094,2114,2730,4094),(5461,4161,4369,5460),(8128,4672,5440,8064),(8188,4228,5460,8188),(511,273,341,510),(1022,546,682,1020),(1023,585,585,1023),(2044,1092,1364,2040),(2046,1170,1170,2046),(4088,2184,2728,4080),(4092,2340,2340,4092),(8176,4368,5456,8160),(8184,4680,4680,8184),(8191,8191,8191,8191)] : List (ℕ × ℕ × ℕ × ℕ)).toFinset
    ∀ W ∈ (range 8192).powerset,
      W.card ≤ 12 →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → x &&& y ∈ A) →
      let D := R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ W, x &&& r.1 = t) ∨
      (r.1 ∈ W ∧ r.2.2.2 ∈ W ∧ ∃ x ∈ W, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))
      4 ≤ D.card → 2 ≤ (D.filter fun r => r.1 ∈ P).card →
      let N := (range 8192 \ W).filter fun x => ∀ y ∈ W, x &&& y ∈ A
      ∀ X ∈ N.powersetCard (83 - W.card),
        ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x &&& y ∉ A

/-- Three live windows have lengths in 9, 10, 13, hence require exact AP rows. -/
def H2 : Prop :=
    let A := ((range 13).biUnion fun a => (Icc 1 12).biUnion fun d =>
      (Icc 1 ((12-a)/d+1)).image fun k => ∑ i ∈ range k, (2:ℕ)^(a+i*d))
    let G := ([63,126,127,252,254,255,504,508,510,511,1008,1016,1020,1022,1023,1365,2016,2032,2040,2044,2046,2047,2730,4032,4064,4080,4088,4092,4094,4095,5460,5461,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset
    let P := ([127,254,508,1016,2032,2047,4064,4094,5461,8128,8188] : List ℕ).toFinset
    let R := ([(127,73,85,126),(254,146,170,252),(508,292,340,504),(1016,584,680,1008),(2032,1168,1360,2016),(2047,1057,1365,2047),(4064,2336,2720,4032),(4094,2114,2730,4094),(5461,4161,4369,5460),(8128,4672,5440,8064),(8188,4228,5460,8188),(511,273,341,510),(1022,546,682,1020),(1023,585,585,1023),(2044,1092,1364,2040),(2046,1170,1170,2046),(4088,2184,2728,4080),(4092,2340,2340,4092),(8176,4368,5456,8160),(8184,4680,4680,8184),(8191,8191,8191,8191)] : List (ℕ × ℕ × ℕ × ℕ)).toFinset
    ∀ W ∈ (range 8192).powerset,
      W.card ≤ 12 →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → x &&& y ∈ A) →
      let D := R.filter (fun r : ℕ × ℕ × ℕ × ℕ =>
      (r.1 ∈ P ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ W, x &&& r.1 = t) ∨
      (r.1 ∈ W ∧ r.2.2.2 ∈ W ∧ ∃ x ∈ W, x ∈ A ∧ (x ∈ G → x ≤ r.1) ∧
        (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1)))
      4 ≤ D.card → 3 ≤ (D.filter fun r => r.1 ∉ P).card →
      let N := (range 8192 \ W).filter fun x => ∀ y ∈ W, x &&& y ∈ A
      ∀ X ∈ N.powersetCard (83 - W.card),
        ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x &&& y ∉ A

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → OMA.R_arxiv_2607_23004_R1_H4_R1.H2 := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  rw [generate_APs] at h₁ h₂
  let A := ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,63,64,65,66,68,72,73,80,84,85,96,112,120,124,126,127,128,129,130,132,136,144,146,160,168,170,192,224,240,248,252,254,255,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,504,508,510,511,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1008,1016,1020,1022,1023,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1365,1536,1792,1920,1984,2016,2032,2040,2044,2046,2047,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,2730,3072,3584,3840,3968,4032,4064,4080,4088,4092,4094,4095,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,5460,5461,6144,7168,7680,7936,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset
  let G := ([63,126,127,252,254,255,504,508,510,511,1008,1016,1020,1022,1023,1365,2016,2032,2040,2044,2046,2047,2730,4032,4064,4080,4088,4092,4094,4095,5460,5461,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset
  let P := ([127,254,508,1016,2032,2047,4064,4094,5461,8128,8188] : List ℕ).toFinset
  let R := ([(127,73,85,126),(254,146,170,252),(508,292,340,504),(1016,584,680,1008),(2032,1168,1360,2016),(2047,1057,1365,2047),(4064,2336,2720,4032),(4094,2114,2730,4094),(5461,4161,4369,5460),(8128,4672,5440,8064),(8188,4228,5460,8188),(511,273,341,510),(1022,546,682,1020),(1023,585,585,1023),(2044,1092,1364,2040),(2046,1170,1170,2046),(4088,2184,2728,4080),(4092,2340,2340,4092),(8176,4368,5456,8160),(8184,4680,4680,8184),(8191,8191,8191,8191)] : List (ℕ × ℕ × ℕ × ℕ)).toFinset
  let B := ([0,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768,1025,1026,1028,1032,1040,1056,1088,1152,1280,1536,2049,2050,2052,2056,2064,2080,2112,2176,2304,2560,3072,4097,4098,4100,4104,4112,4128,4160,4224,4352,4608,5120,6144] : List ℕ).toFinset
  let T := ([1,2,4,7,8,14,15,16,21,28,30,32,42,56,60,63,64,73,84,85,112,120,126,128,146,168,170,224,240,252,255,256,273,292,336,340,448,480,504,510,512,546,584,585,672,680,896,960,1008,1020,1024,1057,1092,1168,1170,1344,1360,1365,1792,1920,2016,2040,2048,2114,2184,2336,2340,2688,2720,2730,3584,3840,4032,4080,4095,4096,4161,4228,4368,4369,4672,4680,5376,5440,5460,7168,7680,8064,8160,8190] : List ℕ).toFinset
  let Q := ([(127,73,85,126),(254,146,170,252),(508,292,340,504),(1016,584,680,1008),(2032,1168,1360,2016),(2047,1057,1365,2047),(4064,2336,2720,4032),(4094,2114,2730,4094),(5461,4161,4369,5460),(8128,4672,5440,8064),(8188,4228,5460,8188)] : List (ℕ × ℕ × ℕ × ℕ)).toFinset
  let K := ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,64,65,66,68,72,73,80,84,85,96,112,120,124,128,129,130,132,136,144,146,160,168,170,192,224,240,248,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1536,1792,1920,1984,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,3072,3584,3840,3968,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,6144,7168,7680,7936] : List ℕ).toFinset
  let S := ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096] : List ℕ).toFinset
  let F := ([31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936] : List ℕ).toFinset
  apply masks A S (fun _ => lift_table _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  intro V small meet avoid single
  have spec := specifications
  obtain ⟨hp,hi,hdis,htr,ups,rows,lg,right,coarse,hk,hk2,hqr,hs⟩ := spec
  have rank := rank_from_tables V A B P T G K F S Q R small meet avoid single
    diagonal_counts hp hi hdis htr ups rows lg right coarse hk hk2 hqr hs (residual V)
  exact extension V A G P R small meet rank h₁ h₂

end OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R2
