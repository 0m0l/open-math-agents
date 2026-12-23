import OMAStatements.S_mo_284067

open OMA.S_mo_284067 Function Order ZFSet
universe u

namespace HierarchyProof

variable {s t x y z c : ZFSet.{u}} {a b d e : Ordinal.{u}}
  {j : ZFSet.{u} → ZFSet.{u}}

def Good (c z : ZFSet.{u}) : Prop :=
  ∀ y, y ∈ z ↔ ∃ w ∈ c, w ∈ z ∧ y ⊆ w

lemma stage (hc : ∀ w ∈ c, Good c w) (hz : Good c z) :
    z = vonNeumann z.rank := by
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    apply ZFSet.ext
    intro y
    rw [mem_vonNeumann]
    refine ⟨rank_lt_of_mem, fun h => ?_⟩
    obtain ⟨v, hv, hl⟩ := ZFSet.lt_rank_iff.mp h
    obtain ⟨w, hw, hwz, hvw⟩ := (hz v).mp hv
    refine (hz y).mpr ⟨w, hw, hwz, ?_⟩
    exact (ih w hwz (hc w hw)) ▸ (subset_vonNeumann.mpr (hl.trans (rank_mono hvw)))

noncomputable def stages (a : Ordinal.{u}) :=
  ZFSet.sep (fun w => w = vonNeumann w.rank) (vonNeumann a)

lemma goodV (h : b ≤ a) : Good (stages a) (vonNeumann b) := by
  intro y
  constructor
  · intro hy
    obtain ⟨r, hr, hyr⟩ := mem_vonNeumann'.mp hy
    exact ⟨vonNeumann r, mem_sep.mpr ⟨vonNeumann_mem_of_lt (hr.trans_le h),
      by rw [rank_vonNeumann]⟩, vonNeumann_mem_of_lt hr, hyr⟩
  · rintro ⟨w, _, hw, hy⟩
    exact mem_vonNeumann.mpr ((rank_mono hy).trans_lt (mem_vonNeumann.mp hw))

def subF (i k : ℕ) : Formula :=
  .all 0 (.imp (.mem 0 i) (.mem 0 k))

lemma sub_spec (hs : IsTransitive s) (v : ℕ → ZFSet.{u}) {i k : ℕ}
    (hi : i ≠ 0) (hk : k ≠ 0) (hv : v i ∈ s) :
    (subF i k).Holds s v ↔ v i ⊆ v k := by
  simp [subF, Formula.Holds, hi, hk, ZFSet.subset_def]
  exact ⟨fun h w hw => h w (hs.mem_trans hw hv) hw, fun h w _ hw => h hw⟩

def goodF : Formula :=
  .all 3 (.iff (.mem 3 2) (.ex 4 (.and (.mem 4 1) (.and (.mem 4 2) (subF 3 4)))))

lemma good_spec (d : Ordinal.{u}) (v : ℕ → ZFSet.{u}) (hz : v 2 ∈ vonNeumann d) :
    goodF.Holds (vonNeumann d) v ↔ Good (v 1) (v 2) := by
  have hs := isTransitive_vonNeumann d
  have aux (y : ZFSet) (hy : y ∈ vonNeumann d) (w : ZFSet) :
      (subF 3 4).Holds (vonNeumann d) (update (update v 3 y) 4 w) ↔ y ⊆ w := by
    rw [sub_spec hs _ (by decide) (by decide) (by simpa)]
    simp
  simp [goodF, Formula.Holds]
  constructor
  · intro h y
    constructor
    · intro hy
      have hys := hs.mem_trans hy hz
      obtain ⟨w, _, hw, hwz, hsub⟩ := (h y hys).mp hy
      exact ⟨w, hw, hwz, (aux y hys w).mp hsub⟩
    · rintro ⟨w, hw, hwz, hsub⟩
      have hws := hs.mem_trans hwz hz
      have hys := mem_vonNeumann.mpr ((rank_mono hsub).trans_lt (mem_vonNeumann.mp hws))
      exact (h y hys).mpr ⟨w, hws, hw, hwz, (aux y hys w).mpr hsub⟩
  · intro h y hy
    constructor
    · intro hym
      obtain ⟨w, hw, hwz, hsub⟩ := (h y).mp hym
      exact ⟨w, hs.mem_trans hwz hz, hw, hwz, (aux y hy w).mpr hsub⟩
    · rintro ⟨w, _, hw, hwz, hsub⟩
      exact (h y).mpr ⟨w, hw, hwz, (aux y hy w).mp hsub⟩

lemma transfer (hj : Elementary s t j) (hx : x ∈ s) (hy : y ∈ s)
    (p : Formula) (P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (h : ∀ (v : ℕ → ZFSet.{u}), v 1 ∈ s → v 2 ∈ s → (p.Holds s v ↔ P s (v 1) (v 2)))
    (k : ∀ (v : ℕ → ZFSet.{u}), v 1 ∈ t → v 2 ∈ t → (p.Holds t v ↔ P t (v 1) (v 2))) :
    P s x y ↔ P t (j x) (j y) := by
  let v : ℕ → ZFSet := fun i => if i = 1 then x else y
  have hv : ∀ i, v i ∈ s := by intro i; unfold v; split <;> assumption
  have ht := fun i => hj.1 _ (hv i)
  simpa [v] using ((h v (hv 1) (hv 2)).symm.trans
    ((hj.2 p v hv).trans (k (j ∘ v) (ht 1) (ht 2))))

def ClosedStages (c : ZFSet.{u}) := ∀ w ∈ c, Good c w

lemma closed_spec (d : Ordinal.{u}) (v : ℕ → ZFSet.{u}) (hc : v 1 ∈ vonNeumann d) :
    (Formula.all 2 (.imp (.mem 2 1) goodF)).Holds (vonNeumann d) v ↔ ClosedStages (v 1) := by
  have aux (w : ZFSet) (hw : w ∈ vonNeumann d) :
      goodF.Holds (vonNeumann d) (update v 2 w) ↔ Good (v 1) w := by
    simpa using good_spec d (update v 2 w) (by simpa)
  simp [Formula.Holds]
  exact ⟨fun h w hw => (aux w ((isTransitive_vonNeumann d).mem_trans hw hc)).mp
    (h w ((isTransitive_vonNeumann d).mem_trans hw hc) hw),
    fun h w hw hmem => (aux w hw).mpr (h w hmem)⟩

lemma imageV (hj : Elementary (vonNeumann d) (vonNeumann e) j)
    (ha : a < d) (hab : j a.toZFSet = b.toZFSet) :
    j (vonNeumann a) = vonNeumann b := by
  have hx := vonNeumann_mem_of_lt ha
  have hc : stages a ∈ vonNeumann d := by
    apply mem_vonNeumann.mpr
    apply lt_of_le_of_lt _ ha
    exact subset_vonNeumann.mp (ZFSet.subset_def.mpr fun _ h => (mem_sep.mp h).1)
  have hclosed : ClosedStages (j (stages a)) := by
    apply (transfer hj hc hx (.all 2 (.imp (.mem 2 1) goodF)) (fun _ x _ => ClosedStages x)
      (fun v h _ => closed_spec d v h) (fun v h _ => closed_spec e v h)).mp
    intro w hw
    obtain ⟨hm, he⟩ := mem_sep.mp hw
    exact he.symm ▸ goodV (mem_vonNeumann.mp hm).le
  have hg := (transfer hj hc hx goodF (fun _ => Good)
    (fun v _ h => good_spec d v h) (fun v _ h => good_spec e v h)).mp (goodV le_rfl)
  have ho : a.toZFSet ∈ vonNeumann d := mem_vonNeumann.mpr (by simpa)
  have hsub := (transfer hj ho hx (subF 1 2) (fun _ x y => x ⊆ y)
    (fun v h _ => sub_spec (isTransitive_vonNeumann d) v (by decide) (by decide) h)
    (fun v h _ => sub_spec (isTransitive_vonNeumann e) v (by decide) (by decide) h)).mp
    (subset_vonNeumann.mpr (by simp))
  have hm := transfer hj ho hx (.mem 1 2) (fun _ x y => x ∈ y)
    (by intros; rfl) (by intros; rfl)
  rw [hab] at hsub hm
  have hr : (j (vonNeumann a)).rank = b := by
    apply le_antisymm
    · by_contra! h
      have hh : b.toZFSet ∈ j (vonNeumann a) := by
        rw [stage hclosed hg, mem_vonNeumann, Ordinal.rank_toZFSet]
        exact h
      simpa [mem_vonNeumann] using hm.mpr hh
    · simpa using rank_mono hsub
  exact (stage hclosed hg).trans (congrArg vonNeumann hr)

def rel : Formula → Formula
  | .mem i k => .mem (i+2) (k+2)
  | .eq i k => .eq (i+2) (k+2)
  | .and p q => .and (rel p) (rel q)
  | .or p q => .or (rel p) (rel q)
  | .imp p q => .imp (rel p) (rel q)
  | .iff p q => .iff (rel p) (rel q)
  | .neg p => .neg (rel p)
  | .all i p => .all (i+2) (.imp (subF (i+2) 1) (rel p))
  | .ex i p => .ex (i+2) (.and (subF (i+2) 1) (rel p))

lemma rel_spec (ha : a < d) (p : Formula) (v : ℕ → ZFSet.{u}) (hv : v 1 = vonNeumann a) :
    (rel p).Holds (vonNeumann d) v ↔ p.Holds (vonNeumann (succ a)) (fun k => v (k+2)) := by
  have guard (v : ℕ → ZFSet.{u}) (hv : v 1 = vonNeumann a) (i : ℕ)
      (x : ZFSet) (hx : x ∈ vonNeumann d) :
      (subF (i+2) 1).Holds (vonNeumann d) (update v (i+2) x) ↔ x ∈ vonNeumann (succ a) := by
    rw [sub_spec (isTransitive_vonNeumann d) _ (by omega) (by decide) (by simpa)]
    simp [hv, subset_vonNeumann]
  have shift (v : ℕ → ZFSet.{u}) (i : ℕ) (x : ZFSet) :
      (fun k => update v (i+2) x (k+2)) = update (fun k => v (k+2)) i x := by
    funext k
    simp [Function.update_apply]
  have inc := vonNeumann_subset_of_le (succ_le_of_lt ha)
  induction p generalizing v with
  | all i p ih =>
    simp only [rel, Formula.Holds]
    have aux (x : ZFSet) := ih (update v (i+2) x) (by simp [hv])
    simp only [shift] at aux
    exact ⟨fun h x hx => (aux x).mp (h x (ZFSet.subset_def.mp inc hx)
      ((guard v hv i x (ZFSet.subset_def.mp inc hx)).mpr hx)),
      fun h x hx hg => (aux x).mpr (h x ((guard v hv i x hx).mp hg))⟩
  | ex i p ih =>
    simp only [rel, Formula.Holds]
    have aux (x : ZFSet) := ih (update v (i+2) x) (by simp [hv])
    simp only [shift] at aux
    constructor
    · rintro ⟨x, hx, hg, hp⟩
      exact ⟨x, (guard v hv i x hx).mp hg, (aux x).mp hp⟩
    · rintro ⟨x, hx, hp⟩
      have h := ZFSet.subset_def.mp inc hx
      exact ⟨x, h, (guard v hv i x h).mpr hx, (aux x).mpr hp⟩
  | _ => simp_all only [rel, Formula.Holds]

lemma restrictV (hj : Elementary (vonNeumann d) (vonNeumann e) j)
    (ha : a < d) (hab : j a.toZFSet = b.toZFSet) :
    Elementary (vonNeumann (succ a)) (vonNeumann (succ b)) j := by
  have he := imageV hj ha hab
  have hb : b < e := by
    simpa [he, mem_vonNeumann] using hj.1 _ (vonNeumann_mem_of_lt ha)
  have inc := ZFSet.subset_def.mp (vonNeumann_subset_of_le (succ_le_of_lt ha))
  constructor
  · intro x hx
    have h := (transfer hj (inc hx) (vonNeumann_mem_of_lt ha) (subF 1 2)
      (fun _ x y => x ⊆ y)
      (fun v h _ => sub_spec (isTransitive_vonNeumann d) v (by decide) (by decide) h)
      (fun v h _ => sub_spec (isTransitive_vonNeumann e) v (by decide) (by decide) h))
    rw [he, subset_vonNeumann, subset_vonNeumann] at h
    simpa only [mem_vonNeumann, lt_succ_iff, ← h] using hx
  · intro p v hv
    let w : ℕ → ZFSet := fun i => if i = 1 then vonNeumann a else v (i-2)
    have hw : ∀ i, w i ∈ vonNeumann d := by
      intro i
      unfold w
      split
      · exact vonNeumann_mem_of_lt ha
      · exact inc (hv _)
    have h := (rel_spec ha p w (by simp [w])).symm.trans
      ((hj.2 (rel p) w hw).trans (rel_spec hb p (j ∘ w) (by simp [w, he])))
    simpa [w, Function.comp_def] using h

end HierarchyProof

theorem OMA.solution : type_of% @OMA.S_mo_284067.main := by
  intro n κ
  constructor
  · rintro ⟨d, e, j, a, hj, hc, h0, ha⟩
    have step (i k : ℕ) (hi : i ≤ n) (hk : k ≤ n) (h : a i < a k) :
        a (i+1) < a (k+1) := by
      have m := (HierarchyProof.transfer hj
        (x := (a i).toZFSet) (y := (a k).toZFSet)
        (mem_vonNeumann.mpr (by simpa using (ha i hi).1))
        (mem_vonNeumann.mpr (by simpa using (ha k hk).1))
        (.mem 1 2) (fun _ x y => x ∈ y) (by intros; rfl) (by intros; rfl)).mp
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
      rwa [(ha i hi).2, (ha k hk).2, Ordinal.toZFSet_mem_toZFSet_iff] at m
    have first : a 0 < a 1 := by
      rcases lt_trichotomy (a 0) (a 1) with h | h | h
      · exact h
      · have m := (ha 0 (Nat.zero_le n)).2
        rw [show 0 + 1 = 1 by rfl, ← h, h0] at m
        exact (hc.1 m).elim
      · have fix := hc.2 (a 1) (h.trans_eq h0)
        have m := (HierarchyProof.transfer hj
          (x := (a 1).toZFSet) (y := (a 0).toZFSet)
          (mem_vonNeumann.mpr (by simpa using h.trans (ha 0 (Nat.zero_le n)).1))
          (mem_vonNeumann.mpr (by simpa using (ha 0 (Nat.zero_le n)).1))
          (.mem 1 2) (fun _ x y => x ∈ y) (by intros; rfl) (by intros; rfl)).mp
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
        rw [fix, (ha 0 (Nat.zero_le n)).2, Ordinal.toZFSet_mem_toZFSet_iff] at m
        exact (lt_irrefl _ m).elim
    have rise (i : ℕ) (hi : i ≤ n) : a i < a (i+1) := by
      induction i with
      | zero => exact first
      | succ i ih => exact step i (i+1) (by omega) hi (ih (by omega))
    obtain ⟨hd, hm⟩ := ha n le_rfl
    refine ⟨j, a, HierarchyProof.restrictV hj hd hm, hc, h0, fun i hi =>
      ⟨lt_succ_iff.mpr ?_, (ha i hi).2⟩⟩
    have aux (k : ℕ) (hik : i ≤ k) (hk : k ≤ n) : a i ≤ a k := by
      induction hik with
      | refl => exact le_rfl
      | step h ih => exact (ih (by omega)).trans (rise _ (by omega)).le
    exact aux n hi le_rfl
  · rintro ⟨j, a, h⟩
    exact ⟨_, _, j, a, h⟩
