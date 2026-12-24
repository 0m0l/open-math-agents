import OMAStatements.S_mo_59545
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_59545

variable {A : Type}

def Dec (X : Ops A) : Ops A where
  cell k x := X.cell (k+1) x
  thin x := X.thin x ∧ X.thin (X.d 0 x)
  d i x := X.d (i+1) x
  s i x := X.s (i+1) x

theorem decLaws {X : Ops A} (L : Laws X) : Laws (Dec X) where
  face := by
    intro k x hx i hi
    have := L.face hx (i+1) (by omega)
    have e : k - 1 + 1 = k + 1 - 1 := by omega
    simpa [Dec, e] using this
  degen := by
    intro k x hx i hi
    have h1 := L.degen hx (i+1) (by omega)
    refine ⟨h1.1, h1.2, ?_⟩
    have h2 := L.dsL hx 0 (i+1) (by omega) (by omega)
    have h3 := L.degen (L.face hx 0 (by omega)) i (by omega)
    change X.thin (X.d 0 (X.s (i+1) x))
    rw [h2]; exact h3.2
  dd := by
    intro k x hx i j hij hj
    have := L.dd hx (i+1) (j+1) (by omega) (by omega)
    have e : j - 1 + 1 = j + 1 - 1 := by omega
    simpa [Dec, e] using this
  dsL := by
    intro k x hx i j hij hj
    have := L.dsL hx (i+1) (j+1) (by omega) (by omega)
    have e : j - 1 + 1 = j + 1 - 1 := by omega
    simpa [Dec, e] using this
  ds := fun hx j hj => L.ds hx (j+1) (by omega)
  dsR := fun hx i j hij hi => L.dsR hx (i+1) (j+1) (by omega) (by omega)
  ss := fun hx i j hij hj => L.ss hx (i+1) (j+1) (by omega) (by omega)
  horn := by
    intro k hk r hr f hf hc
    have hf' : ∀ i, i < k → i ≠ r → X.cell k (f i) := by
      intro i hi hir
      have := hf i hi hir
      have e : k - 1 + 1 = k := by omega
      simpa [Dec, e] using this
    have hc' : ∀ i j, i < j → j < k → i ≠ r → j ≠ r →
        X.d (i+1) (f j) = X.d j (f i) := by
      intro i j hij hj hi hjr
      have := hc i j hij hj hi hjr
      have e : j - 1 + 1 = j := by omega
      simpa [Dec, e] using this
    obtain ⟨g, ⟨g1, g2, g3⟩, gu⟩ := L.horn k hk r hr (fun i => X.d 0 (f i))
      (fun i hi hir => L.face (hf' i hi hir) 0 (by omega))
      (by
        intro i j hij hj hi hjr
        have a1 := L.dd (hf' j hj hjr) 0 (i+1) (by omega) (by omega)
        have a2 := L.dd (hf' i (by omega) hi) 0 j (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at a1
        rw [← a1, hc' i j hij hj hi hjr, a2])
    obtain ⟨y, ⟨y1, y2, y3⟩, yu⟩ := L.horn (k+1) (by omega) (r+1) (by omega)
      (fun i => if i = 0 then g else f (i-1))
      (by
        intro i hi hir
        rcases i with _ | i
        · simpa using g1
        · simpa using hf' i (by omega) (by omega))
      (by
        intro i j hij hj hi hjr
        rcases j with _ | j
        · omega
        rcases i with _ | i
        · simpa using (g3 j (by omega) (by omega)).symm
        · simpa using hc' i j (by omega) (by omega) (by omega) (by omega))
    refine ⟨y, ⟨y1, ⟨y2, ?_⟩, ?_⟩, ?_⟩
    · have := y3 0 (by omega) (by omega)
      simp only [if_true] at this
      rw [this]; exact g2
    · intro i hi hir
      simpa [Dec] using y3 (i+1) (by omega) (by omega)
    · rintro z ⟨z1, ⟨z2, z3⟩, z4⟩
      have z1' : X.cell (k+1) z := z1
      apply yu
      refine ⟨z1, z2, ?_⟩
      intro i hi hir
      rcases i with _ | i
      · simp only [if_true]
        apply gu
        refine ⟨L.face z1' 0 (by omega), z3, ?_⟩
        intro i hi hir
        have a1 := L.dd z1' 0 (i+1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at a1
        rw [← a1]
        exact congrArg _ (z4 i hi hir)
      · simpa [Dec] using z4 i (by omega) (by omega)
  close := by
    intro k x hx hk ht r hr h
    have hx' : X.cell (k+1) x := hx
    have key : ∀ i, i < k → X.d 0 (X.d (i+1) x) = X.d i (X.d 0 x) := by
      intro i hi
      simpa using L.dd hx' 0 (i+1) (by omega) (by omega)
    refine ⟨L.close hx' (by omega) ht.1 (r+1) (by omega) ?_, ?_⟩
    · intro i hi hir
      rcases i with _ | i
      · exact ht.2
      · exact (h i (by omega) (by omega)).1
    · change X.thin (X.d 0 (X.d (r+1) x))
      rw [key r hr]
      refine L.close (L.face hx' 0 (by omega)) hk ht.2 r hr ?_
      intro i hi hir
      rw [← key i hi]
      exact (h i hi hir).2

structure TMap (X : Ops A) (l : List ℕ) (F : List ℕ → A) : Prop where
  cell : ∀ w, w ⊆ l → X.cell w.length (F w)
  face : ∀ w, w ⊆ l → ∀ i, i < w.length → F (w.eraseIdx i) = X.d i (F w)
  deg : ∀ p q a, (p ++ a :: q) ⊆ l →
    F (p ++ a :: a :: q) = X.s p.length (F (p ++ a :: q))
  thin : ∀ w, w ⊆ l → ¬ w.Nodup → X.thin (F w)

theorem decT {X : Ops A} {a l F} (T : TMap X (a :: l) F) :
    TMap (Dec X) l (fun w => F (a :: w)) where
  cell w hw := T.cell (a :: w) (List.cons_subset_cons a hw)
  face w hw i hi := T.face (a :: w) (List.cons_subset_cons a hw) (i+1) (by simpa using hi)
  deg p q b h := T.deg (a :: p) q b (List.cons_subset_cons a h)
  thin w hw hn := by
    refine ⟨T.thin _ (List.cons_subset_cons a hw) (fun h => hn (List.nodup_cons.1 h).2), ?_⟩
    have := T.face (a :: w) (List.cons_subset_cons a hw) 0 (by simp)
    rw [← this]
    exact T.thin w (List.subset_cons_of_subset a hw) hn

theorem sub_of {a : ℕ} {w l : List ℕ} (h : w ⊆ a :: l) (ha : a ∉ w) : w ⊆ l := by
  intro b hb
  rcases List.mem_cons.1 (h hb) with rfl | h'
  · exact absurd hb ha
  · exact h'

theorem er_sub {w l : List ℕ} (h : w ⊆ l) (i : ℕ) : w.eraseIdx i ⊆ l :=
  fun _ hb => h ((List.eraseIdx_sublist w i).subset hb)

theorem uniq (l : List ℕ) : ∀ (X : Ops A), Laws X → ∀ F F', TMap X l F → TMap X l F' →
    F l = F' l → ∀ w, w ⊆ l → F w = F' w := by
  induction l with
  | nil =>
    intro X L F F' T T' h w hw
    rw [List.subset_nil.1 hw]; exact h
  | cons a l ih =>
    intro X L F F' T T' h
    have h1 := ih (Dec X) (decLaws L) _ _ (decT T) (decT T') h
    have h2 : ∀ n w, w.length = n → w ⊆ a :: l → F (a :: w) = F' (a :: w) := by
      intro n
      induction n with
      | zero =>
        intro w hw _
        rw [List.length_eq_zero_iff.1 hw]
        exact h1 [] (by simp)
      | succ n ihn =>
        intro w hn hw
        by_cases ha : a ∈ w
        · have hs : a :: w ⊆ a :: l := List.cons_subset.2 ⟨by simp, hw⟩
          have hnd : ¬ (a :: w).Nodup := fun h => (List.nodup_cons.1 h).1 ha
          have fc : ∀ i, i < (a :: w).length → i ≠ 0 →
              X.d i (F' (a :: w)) = X.d i (F (a :: w)) := by
            intro i hi hi0
            rw [← T.face _ hs i hi, ← T'.face _ hs i hi]
            rcases i with _ | i
            · omega
            · simp only [List.length_cons] at hi
              exact (ihn (w.eraseIdx i) (by rw [List.length_eraseIdx]; split <;> omega)
                (er_sub hw i)).symm
          obtain ⟨y, _, yu⟩ := L.horn (a :: w).length (by simp; omega) 0 (by simp)
            (fun i => X.d i (F (a :: w)))
            (fun i hi _ => L.face (T.cell _ hs) i hi)
            (fun i j hij hj _ _ => L.dd (T.cell _ hs) i j hij hj)
          rw [yu (F (a :: w)) ⟨T.cell _ hs, T.thin _ hs hnd, fun _ _ _ => rfl⟩,
            yu (F' (a :: w)) ⟨T'.cell _ hs, T'.thin _ hs hnd, fc⟩]
        · exact h1 w (sub_of hw ha)
    intro w hw
    have hs : a :: w ⊆ a :: l := List.cons_subset.2 ⟨by simp, hw⟩
    have e1 := T.face _ hs 0 (by simp)
    have e2 := T'.face _ hs 0 (by simp)
    simp only [List.eraseIdx_cons_zero] at e1 e2
    rw [e1, e2, h2 _ w rfl hw]

def IsFill (X : Ops A) (w : List ℕ) (H : List ℕ → A) (y : A) : Prop :=
  X.cell (w.length+1) y ∧ X.thin y ∧ ∀ i, i < w.length → X.d (i+1) y = H (w.eraseIdx i)

open Classical in
noncomputable def HH (X : Ops A) (a : ℕ) (G : List ℕ → A) : ℕ → List ℕ → A
  | 0, w => G w
  | n+1, w => if a ∈ w then
      (if h : ∃ y, IsFill X w (HH X a G n) y then h.choose else G w) else G w

theorem exH (X : Ops A) (a : ℕ) (G : List ℕ → A) : ∃ H : List ℕ → A,
    (∀ w, a ∉ w → H w = G w) ∧
    (∀ w, a ∈ w → (∃ y, IsFill X w H y) → IsFill X w H (H w)) := by
  refine ⟨fun w => HH X a G w.length w, ?_, ?_⟩
  · intro w hw
    change HH X a G w.length w = G w
    generalize w.length = n
    cases n <;> simp [HH, hw]
  · intro w hw
    obtain ⟨n, hn⟩ : ∃ n, w.length = n+1 :=
      Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_of_mem hw; omega)
    have e : IsFill X w (fun w => HH X a G w.length w) = IsFill X w (HH X a G n) := by
      funext y
      unfold IsFill
      have : ∀ i, i < w.length → (w.eraseIdx i).length = n := by
        intro i hi
        rw [List.length_eraseIdx]; split <;> omega
      apply propext
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      simp only [this i hi]
    rw [e]
    intro h
    simp only [hn, HH, if_pos hw, dif_pos h]
    exact h.choose_spec

theorem er_comm : ∀ (w : List ℕ) (i j : ℕ), i < j →
    (w.eraseIdx j).eraseIdx i = (w.eraseIdx i).eraseIdx (j-1)
  | [], _, _, _ => by simp
  | b :: w, 0, j+1, _ => by simp
  | b :: w, i+1, j+1, h => by
    obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    have := er_comm w i (j+1) (by omega)
    simpa using this

theorem er_len {w : List ℕ} {i : ℕ} (h : i < w.length) :
    (w.eraseIdx i).length + 1 = w.length := by
  rw [List.length_eraseIdx]; split <;> omega

theorem ext (l : List ℕ) : l.Nodup → ∀ (X : Ops A), Laws X → ∀ x, X.cell l.length x →
    ∃ F, TMap X l F ∧ F l = x := by
  induction l with
  | nil =>
    intro _ X L x hx
    refine ⟨fun _ => x, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro w hw; rw [List.subset_nil.1 hw]; exact hx
    · intro w hw i hi; rw [List.subset_nil.1 hw] at hi; simp at hi
    · intro p q a h; simp at h
    · intro w hw h; rw [List.subset_nil.1 hw] at h; simp at h
  | cons a l ih =>
    intro hnd X L x hx
    obtain ⟨hal, hl⟩ := List.nodup_cons.1 hnd
    obtain ⟨G, TG, Gx⟩ := ih hl (Dec X) (decLaws L) x hx
    obtain ⟨H, HG, HF⟩ := exH X a G
    have main : ∀ n w, w.length = n → w ⊆ a :: l → X.cell (w.length+1) (H w) ∧
        (∀ i, i < w.length → X.d (i+1) (H w) = H (w.eraseIdx i)) ∧
        (a ∈ w → X.thin (H w) ∧ ∀ y, IsFill X w H y → y = H w) := by
      intro n
      induction n with
      | zero =>
        intro w hn hw
        obtain rfl := List.length_eq_zero_iff.1 hn
        refine ⟨?_, by simp, by simp⟩
        rw [HG [] (by simp)]
        exact TG.cell [] (by simp)
      | succ n ihn =>
        intro w hn hw
        by_cases ha : a ∈ w
        · have h1 := fun i (hi : i < w.length) =>
            ihn (w.eraseIdx i) (by have := er_len hi; omega) (er_sub hw i)
          obtain ⟨y, ⟨y1, y2, y3⟩, yu⟩ := L.horn (w.length+1) (by omega) 0 (by omega)
            (fun i => H (w.eraseIdx (i-1)))
            (by
              intro i hi hi0
              have := (h1 (i-1) (by omega)).1
              rw [er_len (by omega)] at this
              simpa using this)
            (by
              intro i j hij hj hi0 _
              obtain ⟨i, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
              obtain ⟨j, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
              have l1 := er_len (w := w) (i := j+1) (by omega)
              have l2 := er_len (w := w) (i := i) (by omega)
              have e1 := (h1 (j+1) (by omega)).2.1 i (by omega)
              have e2 := (h1 i (by omega)).2.1 j (by omega)
              have e3 := er_comm w i (j+1) (by omega)
              simp only [Nat.add_sub_cancel] at e3 ⊢
              change X.d (i+1) (H (w.eraseIdx (j+1))) = X.d (j+1) (H (w.eraseIdx i))
              rw [e1, e2, e3])
          have hy : IsFill X w H y :=
            ⟨y1, y2, fun i hi => by simpa using y3 (i+1) (by omega) (by omega)⟩
          have un : ∀ z, IsFill X w H z → z = y := by
            intro z hz
            apply yu
            refine ⟨hz.1, hz.2.1, ?_⟩
            intro i hi hi0
            obtain ⟨i, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
            simpa using hz.2.2 i (by omega)
          have hH := HF w ha ⟨y, hy⟩
          exact ⟨hH.1, hH.2.2, fun _ => ⟨hH.2.1, fun z hz => (un z hz).trans (un _ hH).symm⟩⟩
        · have hw' := sub_of hw ha
          refine ⟨?_, ?_, fun h => absurd h ha⟩
          · rw [HG w ha]; exact TG.cell w hw'
          · intro i hi
            rw [HG w ha, HG (w.eraseIdx i) (fun h => ha ((List.eraseIdx_sublist w i).subset h))]
            exact (TG.face w hw' i hi).symm
    have Hc := fun w hw => (main _ w rfl hw).1
    have Hd := fun w hw => (main _ w rfl hw).2.1
    have Ht := fun w hw ha => ((main _ w rfl hw).2.2 ha).1
    have Hu := fun w hw ha => ((main _ w rfl hw).2.2 ha).2
    have Ha : ∀ n w, w.length = n → w ⊆ a :: l → H (a :: w) = X.s 0 (H w) := by
      intro n
      induction n with
      | zero =>
        intro w hn hw
        symm
        apply Hu (a :: w) (List.cons_subset.2 ⟨by simp, hw⟩) (by simp)
        have dg := L.degen (Hc w hw) 0 (by omega)
        refine ⟨dg.1, dg.2, ?_⟩
        intro i hi
        obtain rfl : i = 0 := by simp only [List.length_cons] at hi; omega
        simpa using (L.ds (Hc w hw) 0 (by omega)).2
      | succ n ihn =>
        intro w hn hw
        symm
        apply Hu (a :: w) (List.cons_subset.2 ⟨by simp, hw⟩) (by simp)
        have dg := L.degen (Hc w hw) 0 (by omega)
        refine ⟨dg.1, dg.2, ?_⟩
        intro i hi
        simp only [List.length_cons] at hi
        rcases i with _ | i
        · simpa using (L.ds (Hc w hw) 0 (by omega)).2
        · rw [L.dsR (Hc w hw) (i+1) 0 (by omega) (by omega), Hd w hw i (by omega),
            List.eraseIdx_cons_succ,
            ihn _ (by have := er_len (w := w) (i := i) (by omega); omega) (er_sub hw i)]
    have Hs : ∀ n p q b, (p ++ b :: q).length = n → (p ++ b :: q) ⊆ a :: l →
        H (p ++ b :: b :: q) = X.s (p.length+1) (H (p ++ b :: q)) := by
      intro n
      induction n with
      | zero => intro p q b hn; simp at hn
      | succ n ihn =>
        intro p q b hn hw
        have hw2 : (p ++ b :: b :: q) ⊆ a :: l := by
          intro c hc; apply hw; simp at hc ⊢; tauto
        by_cases ha : a ∈ p ++ b :: q
        · have ha2 : a ∈ p ++ b :: b :: q := by simp at ha ⊢; tauto
          symm
          apply Hu _ hw2 ha2
          have hlen : (p ++ b :: q).length = p.length + q.length + 1 := by simp; omega
          have hC := Hc _ hw
          have dg := L.degen hC (p.length+1) (by omega)
          have hlen2 : (p ++ b :: b :: q).length = (p ++ b :: q).length + 1 := by simp; omega
          refine ⟨by rw [hlen2]; exact dg.1, dg.2, ?_⟩
          intro i hi
          rw [hlen2] at hi
          rcases lt_trichotomy i p.length with h | h | h
          · rw [L.dsL hC (i+1) (p.length+1) (by omega) (by omega), Hd _ hw i (by omega)]
            have hl := er_len h
            have e1 : (p ++ b :: q).eraseIdx i = p.eraseIdx i ++ b :: q :=
              List.eraseIdx_append_of_lt_length h _
            have e2 : (p ++ b :: b :: q).eraseIdx i = p.eraseIdx i ++ b :: b :: q :=
              List.eraseIdx_append_of_lt_length h _
            rw [e1, e2, ihn (p.eraseIdx i) q b (by simp at hn ⊢; omega) (by
              rw [← e1]; exact er_sub hw i), hl]
            simp
          · subst h
            rw [(L.ds hC (p.length+1) (by omega)).1,
              List.eraseIdx_append_of_length_le le_rfl]
            simp
          · obtain ⟨c, rfl⟩ : ∃ c, i = p.length + 1 + c := ⟨i - p.length - 1, by omega⟩
            have e2 : (p ++ b :: b :: q).eraseIdx (p.length+1+c) = p ++ b :: (b :: q).eraseIdx c := by
              rw [List.eraseIdx_append_of_length_le (by omega)]
              have : p.length + 1 + c - p.length = c + 1 := by omega
              rw [this]; simp
            rw [e2]
            rcases c with _ | c
            · simpa using (L.ds hC (p.length+1) (by omega)).2
            · have e1 : (p ++ b :: q).eraseIdx (p.length+1+c) = p ++ b :: q.eraseIdx c := by
                rw [List.eraseIdx_append_of_length_le (by omega)]
                have : p.length + 1 + c - p.length = c + 1 := by omega
                rw [this]; simp
              have hq := er_len (w := q) (i := c) (by omega)
              have := L.dsR hC (p.length+1+c+1) (p.length+1) (by omega) (by omega)
              change X.d (p.length+1+c+1+1) _ = _
              rw [this, Hd _ hw _ (by omega), e1, List.eraseIdx_cons_succ,
                ihn p (q.eraseIdx c) b (by simp at hn ⊢; omega) (by
                  rw [← e1]; exact er_sub hw _)]
        · have ha2 : a ∉ p ++ b :: b :: q := by simp at ha ⊢; tauto
          rw [HG _ ha, HG _ ha2]
          exact TG.deg p q b (sub_of hw ha)
    refine ⟨fun w => X.d 0 (H w), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro w hw
      exact L.face (Hc w hw) 0 (by omega)
    · intro w hw i hi
      have := L.dd (Hc w hw) 0 (i+1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [← this, Hd w hw i hi]
    · intro p q b hw
      have := L.dsL (Hc _ hw) 0 (p.length+1) (by omega) (by simp)
      simp only [Nat.add_sub_cancel] at this
      change X.d 0 (H _) = _
      rw [Hs _ p q b rfl hw, this]
    · intro w hw hn
      by_cases ha : a ∈ w
      · have hpos := List.length_pos_of_mem ha
        refine L.close (Hc w hw) (by omega) (Ht w hw ha) 0 (by omega) ?_
        intro i hi hi0
        obtain ⟨i, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
        have hi' : i < w.length := by omega
        rw [Hd w hw i hi']
        by_cases hb : a ∈ w.eraseIdx i
        · exact Ht _ (er_sub hw i) hb
        · rw [HG _ hb]
          refine (TG.thin _ (sub_of (er_sub hw i) hb) ?_).1
          intro hnd'
          apply hn
          have hp : (w[i] :: w.eraseIdx i).Perm w := List.getElem_cons_eraseIdx_perm hi'
          have hai : a = w[i] := by
            rcases List.mem_cons.1 (hp.mem_iff.2 ha) with h | h
            · exact h
            · exact absurd h hb
          rw [← hp.nodup_iff, ← hai]
          exact List.nodup_cons.2 ⟨hb, hnd'⟩
      · change X.thin (X.d 0 (H w))
        rw [HG w ha]
        exact (TG.thin w (sub_of hw ha) hn).2
    · have hs : l ⊆ a :: l := List.subset_cons_self a l
      change X.d 0 (H (a :: l)) = x
      rw [Ha _ l rfl hs, (L.ds (Hc l hs) 0 (by omega)).1, HG l hal, Gx]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_59545 in
theorem OMA.solution : type_of% @OMA.S_mo_59545.main := by
  intro n A X S
  have L : Laws X := S.toLaws
  have h : ∀ (l : List ℕ) (x : A), ∃ F : List ℕ → A,
      l.Nodup → X.cell l.length x → TMap X l F ∧ F l = x := by
    intro l x
    by_cases h : l.Nodup ∧ X.cell l.length x
    · obtain ⟨F, hF⟩ := ext l h.1 X L x h.2
      exact ⟨F, fun _ _ => hF⟩
    · exact ⟨fun _ => x, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose R hR using h
  refine ⟨R, ?_⟩
  intro l hl x hx
  obtain ⟨T, Tx⟩ := hR l x hl hx
  refine ⟨Tx, fun w hw => ⟨T.cell w hw, T.face w hw, ?_, ?_⟩⟩
  · rintro p q a rfl
    exact T.deg p q a hw
  · rintro m hm f rfl v hv
    have hc := T.cell _ hw
    rw [List.length_map] at hc
    obtain ⟨T', Tx'⟩ := hR m _ hm hc
    have hsub : ∀ u, u ⊆ m → u.map f ⊆ l := fun u hu b hb => hw (List.map_subset f hu hb)
    refine uniq m X L _ (fun v => R l x (v.map f)) T' ⟨?_, ?_, ?_, ?_⟩ Tx' v hv
    · intro u hu
      simpa using T.cell _ (hsub u hu)
    · intro u hu i hi
      have := T.face _ (hsub u hu) i (by simpa using hi)
      simpa [List.eraseIdx_map] using this
    · intro p q a h
      have := T.deg (p.map f) (q.map f) (f a) (by simpa using hsub _ h)
      simpa using this
    · intro u hu hn
      exact T.thin _ (hsub u hu) (fun h => hn (List.Nodup.of_map f h))
