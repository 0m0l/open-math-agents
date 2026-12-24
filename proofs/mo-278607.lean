import OMAStatements.S_mo_278607

open OMA.S_mo_278607
open ZFSet Ordinal Order WellFounded

namespace OMA.P_mo_278607

noncomputable def L (n : ℕ) : Ordinal.{0} := omega0 + n
theorem L_lt {n m : ℕ} : L n < L m ↔ n < m := by simp [L]
theorem L_mono {n m : ℕ} (h : n ≤ m) : L n ≤ L m :=
  by simpa only [L, add_le_add_iff_left, Nat.cast_le] using h
theorem L_next (n : ℕ) : L (n+1) = L n + 1 := by simp [L, Nat.cast_succ, add_assoc]
noncomputable def a (n : ℕ) : ZFSet.{0} := (L (n+1)).toZFSet
noncomputable def b (k n : ℕ) : ZFSet.{0} := {a (n+k)}
theorem ar (n : ℕ) : rank (a n) = L (n+1) := rank_toZFSet _
theorem br (k n : ℕ) : rank (b k n) = L (n+k+2) := by
  rw [b, rank_singleton, ar, Order.succ_eq_add_one, ← L_next]
theorem ai : Function.Injective a := by
  intro n m h
  have h' := congrArg rank h
  rw [ar, ar] at h'
  by_contra hn
  rcases lt_or_gt_of_ne hn with hh | hh
  · exact (L_lt.mpr (Nat.succ_lt_succ hh)).ne h'
  · exact (L_lt.mpr (Nat.succ_lt_succ hh)).ne h'.symm
theorem bi (k : ℕ) : Function.Injective (b k) := by
  intro n m h
  have := ai (ZFSet.singleton_injective h)
  omega
theorem disj (k n m : ℕ) : a n ≠ b k m := by
  intro h
  have he : (∅ : ZFSet.{0}) ∈ a n := by
    rw [a, ← toZFSet_zero, toZFSet_mem_toZFSet_iff]
    exact (omega0_pos.trans_le (by simpa [L] using L_mono (Nat.zero_le (n+1)))) 
  rw [h, b, ZFSet.mem_singleton] at he
  have := congrArg rank he
  rw [rank_empty, ar] at this
  have hp : 0 < L (m+k+1) := omega0_pos.trans_le (by simpa [L] using L_mono (Nat.zero_le (m+k+1)))
  exact hp.ne this 
noncomputable def sw (k : ℕ) (x : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if h : ∃ n, a n = x then b k h.choose
    else if h : ∃ n, b k n = x then a h.choose else x
theorem swa (k n : ℕ) : sw k (a n) = b k n := by
  classical
  unfold sw
  rw [dif_pos (show ∃ m, a m = a n from ⟨n,rfl⟩)]
  congr 1
  exact ai (Exists.choose_spec (show ∃ m, a m = a n from ⟨n,rfl⟩))
theorem swb (k n : ℕ) : sw k (b k n) = a n := by
  classical
  unfold sw
  rw [dif_neg (show ¬ ∃ m, a m = b k n from fun ⟨m,hm⟩ => disj k m n hm)]
  rw [dif_pos (show ∃ m, b k m = b k n from ⟨n,rfl⟩)]
  congr 1
  exact bi k (Exists.choose_spec (show ∃ m, b k m = b k n from ⟨n,rfl⟩))
theorem swfix (k : ℕ) (x : ZFSet.{0}) (ha : ¬ ∃ n, a n = x)
    (hb : ¬ ∃ n, b k n = x) : sw k x = x := by
  classical
  simp [sw,ha,hb]
theorem swi (k : ℕ) (x : ZFSet.{0}) : sw k (sw k x) = x := by
  by_cases ha : ∃ n, a n = x
  · obtain ⟨n,rfl⟩ := ha; rw [swa, swb]
  by_cases hb : ∃ n, b k n = x
  · obtain ⟨n,rfl⟩ := hb; rw [swb,swa]
  rw [swfix k x ha hb, swfix k x ha hb]
theorem swbound (k m : ℕ) (x : ZFSet.{0}) (h : rank x < L m) :
    rank (sw k x) < L (m+k+1) := by
  by_cases ha : ∃ n, a n = x
  · obtain ⟨n,rfl⟩ := ha
    rw [swa, br, L_lt]
    rw [ar,L_lt] at h
    omega
  by_cases hb : ∃ n, b k n = x
  · obtain ⟨n,rfl⟩ := hb
    rw [swb, ar, L_lt]
    rw [br,L_lt] at h
    omega
  rw [swfix k x ha hb]
  exact h.trans_le (L_mono (by omega))
theorem swlow (k : ℕ) (x : ZFSet.{0}) (h : rank x ≤ omega0) : sw k x = x := by
  apply swfix
  · rintro ⟨n,rfl⟩; rw [ar] at h
    exact (not_le_of_gt (L_lt.mpr (show 0 < n+1 by omega))) (by simpa [L] using h)
  · rintro ⟨n,rfl⟩; rw [br] at h
    exact (not_le_of_gt (L_lt.mpr (show 0 < n+k+2 by omega))) (by simpa [L] using h)
def D := {x : ZFSet.{0} // ∃ n, rank x < L n}
noncomputable def E (k : ℕ) (z x : D) : Prop := z.val ∈ sw k x.val
theorem eBound (k : ℕ) (x : D) : ∃ n, ∀ z : D, E k z x → rank z.val < L n := by
  obtain ⟨n,hn⟩ := x.property
  exact ⟨n+k+1,fun z hz => (rank_lt_of_mem hz).trans (swbound k n x.val hn)⟩
theorem repr (k : ℕ) (P : D → Prop) (m : ℕ)
    (h : ∀ z : D, P z → rank z.val < L m) : ∃ x : D, ∀ z, E k z x ↔ P z := by
  let y := (vonNeumann (L m)).sep (fun u => ∃ z : D, P z ∧ z.val = u)
  have hy : rank y < L (m+1) := by
    rw [L_next, lt_add_one_iff]
    exact (rank_mono sep_subset).trans_eq (rank_vonNeumann _)
  refine ⟨⟨sw k y, ⟨m+1+k+1, swbound k (m+1) y hy⟩⟩, fun z => ?_⟩
  change z.val ∈ sw k (sw k y) ↔ P z
  rw [swi]
  simp only [y, mem_sep, mem_vonNeumann]
  constructor
  · rintro ⟨_,w,hw,he⟩; rwa [show w = z from Subtype.ext he] at hw
  · exact fun hz => ⟨h z hz,z,hz,rfl⟩
theorem uniform (k m : ℕ) (x z : D) (hx : rank x.val < L m) (hz : E k z x) :
    rank z.val < L (m+k+1) := (rank_lt_of_mem hz).trans (swbound k m x.val hx)
noncomputable def ordD (o : Ordinal.{0}) (h : o ≤ omega0) : D :=
  ⟨o.toZFSet, ⟨1, by rw [rank_toZFSet]; exact h.trans_lt (by simpa [L] using L_lt.mpr (show 0 < 1 by decide))⟩⟩
theorem ordE (k : ℕ) (o : Ordinal.{0}) (h : o ≤ omega0) (z : D) :
    E k z (ordD o h) ↔ z.val ∈ o.toZFSet := by
  change z.val ∈ sw k o.toZFSet ↔ _
  rw [swlow k _ (by simpa)]
theorem model (k : ℕ) : SecondOrderZermelo D (E k) := by
  classical
  constructor
  · intro x y h
    apply Subtype.ext
    have he : sw k x.val = sw k y.val := by
      apply ZFSet.ext
      intro z
      constructor <;> intro hz
      · obtain ⟨n,hn⟩ := x.property
        exact (h ⟨z,⟨n+k+1,(rank_lt_of_mem hz).trans (swbound k n x.val hn)⟩⟩).mp hz
      · obtain ⟨n,hn⟩ := y.property
        exact (h ⟨z,⟨n+k+1,(rank_lt_of_mem hz).trans (swbound k n y.val hn)⟩⟩).mpr hz
    simpa only [swi] using congrArg (sw k) he
  · obtain ⟨x,hx⟩ := repr k (fun _ => False) 0 (by simp)
    exact ⟨x,fun z hz => (hx z).mp hz⟩
  · intro x y
    obtain ⟨n,hn⟩ := x.property
    obtain ⟨m,hm⟩ := y.property
    apply repr k _ (max n m)
    rintro z (rfl|rfl)
    · exact hn.trans_le (L_mono (le_max_left _ _))
    · exact hm.trans_le (L_mono (le_max_right _ _))
  · intro x
    obtain ⟨n,hn⟩ := eBound k x
    apply repr k _ (n+k+1)
    rintro z ⟨y,hy,hz⟩
    exact uniform k n y z (hn y hy) hz
  · intro x
    obtain ⟨n,hn⟩ := eBound k x
    apply repr k _ (n+1+k+1)
    intro y hy
    have hr : rank (sw k y.val) ≤ L n := by
      apply rank_le_iff.mpr
      intro z hz
      obtain ⟨m,hm⟩ := y.property
      let w : D := ⟨z,⟨m+k+1,(rank_lt_of_mem hz).trans (swbound k m y.val hm)⟩⟩
      exact hn w (hy w hz)
    have := swbound k (n+1) (sw k y.val) (hr.trans_lt (L_lt.mpr (Nat.lt_succ_self n)))
    simpa only [swi] using this
  · let i := ordD omega0 le_rfl
    let e := ordD 0 (by exact bot_le)
    refine ⟨i,e,?_,?_,?_⟩
    · intro z hz
      simpa [e,ordE, toZFSet_zero] using hz
    · change E k (ordD 0 _) (ordD omega0 _)
      rw [ordE]; exact toZFSet_mem_toZFSet_iff.mpr omega0_pos
    · intro x hx
      change E k x (ordD omega0 _) at hx
      rw [ordE,mem_toZFSet_iff] at hx
      obtain ⟨o,ho,he⟩ := hx
      have hs : o+1 < omega0 := by
        obtain ⟨n,rfl⟩ := lt_omega0.mp ho
        rw [← Nat.cast_succ]
        exact natCast_lt_omega0 (n+1)
      refine ⟨ordD (o+1) hs.le, ?_,fun z => ?_⟩
      · change E k (ordD (o+1) _) (ordD omega0 _)
        rw [ordE]; exact toZFSet_mem_toZFSet_iff.mpr hs
      · have hx' : x = ordD o ho.le := Subtype.ext he.symm
        rw [hx',ordE,ordE,toZFSet_add_one,mem_insert_iff]
        change (z.val = (ordD o ho.le).val ∨ z.val ∈ o.toZFSet) ↔ _
        exact or_congr (Subtype.ext_iff.symm) Iff.rfl
  · intro x P
    obtain ⟨n,hn⟩ := eBound k x
    exact repr k _ n (fun z hz => hn z hz.1)
  · intro x h hd
    choose f hf using h
    obtain ⟨n,hn⟩ := eBound k x
    obtain ⟨c,hc⟩ := repr k (fun z => ∃ y : D, ∃ hy : E k y x, f y hy = z) (n+k+1)
      (by rintro z ⟨y,hy,rfl⟩; exact uniform k n y _ (hn y hy) (hf y hy))
    refine ⟨c,fun y hy => ⟨f y hy,⟨hf y hy,(hc _).mpr ⟨y,hy,rfl⟩⟩,?_⟩⟩
    intro z hz
    obtain ⟨w,hw,he⟩ := (hc z).mp hz.2
    by_cases heq : y = w
    · subst w; exact he.symm
    · exact False.elim (hd y w hy hw heq z hz.1 (he ▸ hf w hw))

noncomputable def chain (n : ℕ) : D :=
  ⟨a n,⟨n+2,by rw [ar,L_lt]; omega⟩⟩
theorem chainE (k n : ℕ) (z : D) : E k z (chain n) ↔ z = chain (n+k) := by
  change z.val ∈ sw k (a n) ↔ _
  rw [swa,b, ZFSet.mem_singleton]
  change z.val = (chain (n+k)).val ↔ z = chain (n+k)
  exact Subtype.ext_iff.symm
theorem chainInj : Function.Injective chain := fun _ _ h => ai (congrArg Subtype.val h)
theorem foundation1 : Foundation D (E 1) := by
  classical
  intro x hx
  obtain ⟨m,hm⟩ := eBound 1 x
  by_cases h : ∃ n, E 1 (chain n) x
  · obtain ⟨n,hn⟩ := h
    have hb : ∀ j, E 1 (chain j) x → j ≤ m := by
      intro j hj
      have hh := hm _ hj
      change rank (a j) < L m at hh
      rw [ar,L_lt] at hh; omega
    let j := Nat.findGreatest (fun n => E 1 (chain n) x) m
    have hj : E 1 (chain j) x := Nat.findGreatest_spec (P := fun n => E 1 (chain n) x) (hb n hn) hn
    refine ⟨chain j,hj,fun z hz he => ?_⟩
    rw [chainE] at he
    subst z
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (hb _ hz) hz
  · obtain ⟨y,hy,hmin⟩ := (InvImage.wf rank Ordinal.lt_wf).has_min {u : ZFSet.{0} | ∃ z : D, E 1 z x ∧ z.val = u}
      (by obtain ⟨z,hz⟩ := hx; exact ⟨z.val,z,hz,rfl⟩)
    obtain ⟨w,hw,rfl⟩ := hy
    obtain ⟨v,hv⟩ := hx
    have hna : ¬ ∃ n, a n = w.val := by
      rintro ⟨n,hn⟩
      exact h ⟨n, by simpa only [show chain n = w from Subtype.ext hn] using hw⟩
    refine ⟨w,hw,fun z hz he => ?_⟩
    by_cases hb : ∃ n, b 1 n = w.val
    · obtain ⟨n,hn⟩ := hb
      have hh : z.val ∈ a n := by simpa [E,← hn,swb] using he
      exact hmin z.val ⟨z,hz,rfl⟩ (show rank z.val < rank w.val from (rank_lt_of_mem hh).trans (by rw [← hn,ar,br,L_lt]; omega))
    · exact hmin z.val ⟨z,hz,rfl⟩ (rank_lt_of_mem (by simpa [E,swfix 1 w.val hna hb] using he))

end OMA.P_mo_278607

open OMA.P_mo_278607

theorem OMA.solution : type_of% @OMA.S_mo_278607.main := by
  classical
  refine ⟨?_,⟨D,E 1,model 1,foundation1,?_,chain,chainInj,chainE 1⟩,
    ⟨D,E 0,model 0,?_,chain 0,by simpa using chainE 0 0⟩⟩
  · intro D' E' h
    constructor
    · intro hf x
      rw [wellFounded_iff_has_min]
      intro s hs
      obtain ⟨y,hy⟩ := h.separation x (fun z => ∃ w : {v : D' // E' v x}, w ∈ s ∧ w.val = z)
      obtain ⟨w,hw,hmin⟩ := hf y (by obtain ⟨z,hz⟩ := hs; exact ⟨z.val,(hy _).mpr ⟨z.property,z,hz,rfl⟩⟩)
      obtain ⟨hx,z,hz,rfl⟩ := (hy _).mp hw
      exact ⟨z,hz,fun v hv => hmin v.val ((hy _).mpr ⟨v.property,v,hv,rfl⟩)⟩
    · intro hf x hx
      obtain ⟨z,hz,hm⟩ := (hf x).has_min Set.univ (by obtain ⟨w,hw⟩ := hx; exact ⟨⟨w,hw⟩,Set.mem_univ _⟩)
      exact ⟨z.val,z.property,fun w hw => hm ⟨w,hw⟩ (Set.mem_univ _)⟩
  · intro hw
    obtain ⟨z,⟨n,rfl⟩,hm⟩ := hw.has_min (Set.range chain) ⟨chain 0,⟨0,rfl⟩⟩
    exact hm _ ⟨n+1,rfl⟩ ((chainE 1 n _).mpr rfl)
  · intro hf
    have he : E 0 (chain 0) (chain 0) := (chainE 0 0 _).mpr rfl
    obtain ⟨z,hz,hm⟩ := hf _ ⟨_,he⟩
    have hz' : z = chain 0 := (chainE 0 0 _).mp hz
    subst z
    exact hm _ he he
