import OMAStatements.S_mo_229809
namespace OMA_Helpers
open OMA.S_mo_229809 Order ZFSet
open scoped Classical ZFSet
noncomputable section

variable {L a b : O} {p : Pure} {A B S H : Z}

lemma vm : V_ a ∈ V_ b ↔ a < b := by rw [mem_vonNeumann, rank_vonNeumann]

lemma small (ha : a < L) (hs : S ⊆ V_ a) : S ∈ V_ L :=
  mem_vonNeumann.mpr ((subset_vonNeumann.mp hs).trans_lt ha)

lemma ps (hl : IsSuccLimit L) (hA : A ∈ V_ L) (hB : B ∈ V_ L)
    (q : Z → Z → Prop) : pairSep q A B ∈ V_ L := by
  apply mem_vonNeumann.mpr
  have h : pairSep q A B ⊆ (A ∪ B).powerset.powerset := by
    intro x hx
    exact (mem_sep.mp hx).1
  apply (rank_mono h).trans_lt
  rw [rank_powerset, rank_powerset, rank_union]
  exact hl.succ_lt (hl.succ_lt (max_lt (mem_vonNeumann.mp hA) (mem_vonNeumann.mp hB)))

lemma pm {q : Z → Z → Prop} {x y : Z} :
    pair x y ∈ pairSep q A B ↔ x ∈ A ∧ y ∈ B ∧ q x y := by
  rw [mem_pairSep]
  constructor
  · rintro ⟨u, hu, v, hv, he, h⟩
    obtain ⟨rfl,rfl⟩ := pair_injective he
    exact ⟨hu,hv,h⟩
  · exact fun ⟨hx,hy,h⟩ => ⟨_,hx,_,hy,rfl,h⟩

def good (L : O) (R : O → Z → Prop) (A S : Z) :=
  S ⊆ A ∧ S ≠ ∅ ∧ ∀ b < L, IsSuccLimit b → V_ b ∈ A → ¬ R b (S ∩ V_ b)

def best (L : O) (p : Pure) (R : O → Z → Prop) (A S : Z) :=
  good L R A S ∧ ∀ T ∈ V_ L, good L R A T → ¬ prior L p T S

def predH (H : Z) (b : O) (T : Z) := pair (V_ b) T ∈ H

def guess (L : O) (p : Pure) (a : O) : Z → Prop :=
  best L p (fun b => if _h : b < a then guess L p b else fun _ => False) (V_ a)
termination_by a

lemma congrBest {R Q : O → Z → Prop}
    (h : ∀ b < L, IsSuccLimit b → b < a → ∀ T, T ⊆ V_ b → (R b T ↔ Q b T)) :
    best L p R (V_ a) S ↔ best L p Q (V_ a) S := by
  have e : good L R (V_ a) = good L Q (V_ a) := by
    funext T
    unfold good
    simp only [vm]
    apply propext
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun b =>
      forall_congr' fun hb => forall_congr' fun hi => forall_congr' fun hl =>
      not_congr (h b hb hi hl _ ?_)
    exact fun _ hx => (mem_inter.mp hx).2
  unfold best
  rw [e]

lemma geq : guess L p a S ↔ best L p (guess L p) (V_ a) S := by
  rw [guess]
  apply congrBest
  intro b _ _ h T _
  simp [h]

def predicts (L : O) (p : Pure) (A S : Z) :=
  ∃ H ∈ V_ L, (∀ b < L, IsSuccLimit b → V_ b ∈ A →
    ∀ T ∈ V_ L, predH H b T ↔ best L p (predH H) (V_ b) T) ∧ best L p (predH H) A S

lemma prediction (hl : IsSuccLimit L) (ha : a < L) :
    predicts L p (V_ a) S ↔ guess L p a S := by
  rw [geq]
  constructor
  · rintro ⟨H, _, hh, hs⟩
    refine (congrBest (R := predH H) ?_).mp hs
    intro b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro hb hi hba T ht
      rw [hh b hb hi (vm.mpr hba) T (small hb ht), geq]
      exact congrBest fun c hc hj hcb => ih c hcb hc hj (hcb.trans hba)
  · intro hs
    let H := pairSep (fun x y => guess L p x.rank y) (V_ a) (V_ a)
    have h : ∀ b < a, ∀ T, predH H b T ↔ guess L p b T := by
      intro b hb T
      unfold predH H
      rw [pm, rank_vonNeumann]
      exact ⟨fun e => e.2.2, fun e => ⟨vm.mpr hb, small hb (geq.mp e).1.1, e⟩⟩
    refine ⟨H, ps hl (vm.mpr ha) (vm.mpr ha) _, ?_, ?_⟩
    · intro b _ _ hba T _
      rw [h b (vm.mp hba), geq]
      exact congrBest fun c _ _ hcb U _ => (h c (hcb.trans (vm.mp hba)) U).symm
    · exact (congrBest fun b _ _ hb T _ => (h b hb T).symm).mp hs



def gf (i j k : ℕ) : Formula :=
  .conj (.sub (.v i) (.v j)) (.conj (.neg (.eq (.v i) .empty))
    (.levels (.imp (.mem (.v 0) (.v (j+1)))
      (.neg (.mem (.pair (.v 0) (.cap (.v (i+1)) (.v 0))) (.v (k+1)))))))

def bf (i j k : ℕ) : Formula :=
  .conj (gf i j k) (.all (.imp (gf 0 (j+1) (k+1)) (.neg (.lt (.v 0) (.v (i+1))))))

def pf (i j : ℕ) : Formula :=
  .ex (.conj (.levels (.imp (.mem (.v 0) (.v (i+2))) (.all
    (.iff (.mem (.pair (.v 1) (.v 0)) (.v 2)) (bf 0 1 2)))))
    (bf (j+1) (i+1) 0))

lemma pg (i j k : ℕ) (w : List Z) :
    holds L p (gf i j k) w ↔ good L (predH (atVar w k)) (atVar w j) (atVar w i) := by
  simp [gf, holds, val, atVar, good, predH]

lemma pb (i j k : ℕ) (w : List Z) :
    holds L p (bf i j k) w ↔ best L p (predH (atVar w k)) (atVar w j) (atVar w i) := by
  simp [bf, holds, pg, val, atVar, best]

lemma pp (i j : ℕ) (w : List Z) :
    holds L p (pf i j) w ↔ predicts L p (atVar w i) (atVar w j) := by
  simp [pf, holds, pb, val, atVar, predicts, predH]

lemma bit {x y : Z} :
    pair x y ∈ toggle A S ↔ x ∈ A ∧
      y = ZFSet.sep (fun z => ¬ (z ∈ x ↔ pair x z ∈ S)) A := by
  unfold toggle graph
  rw [pm]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun ⟨hx,he⟩ => ⟨hx,mem_powerset.mpr
    (by rw [he]; exact fun _ h => (mem_sep.mp h).1),he⟩⟩

lemma dom (h : toggle A ∅ = toggle B ∅) : A ⊆ B := by
  intro x hx
  have t := (bit (S := ∅)).mpr ⟨hx,rfl⟩
  rw [h] at t
  exact (bit.mp t).1

def rel (L : O) (p : Pure) (x y : Z) :=
  ∃ a < L, IsSuccLimit a ∧ x = toggle (V_ a) ∅ ∧
    ∃ S ∈ V_ L, predicts L p (V_ a) S ∧ y = toggle (V_ a) S

def rf (i j : ℕ) : Formula :=
  .someLevel (.conj (.eq (.v (i+1)) (.flip (.v 0) .empty))
    (.ex (.conj (pf 1 0) (.eq (.v (j+2)) (.flip (.v 1) (.v 0))))))

lemma prf (i j : ℕ) (w : List Z) :
    holds L p (rf i j) w ↔ rel L p (atVar w i) (atVar w j) := by
  simp [rf, holds, pp, val, atVar, rel]

lemma build (hl : IsSuccLimit L) (hp : orders L p) :
    ∃ T, definable L p T ∧ ∀ x y, rel L p x y → T x = y := by
  have uniq : ∀ x y z, rel L p x y → rel L p x z → y = z := by
    rintro x y z ⟨a,ha,_,rfl,S,hs,hS,rfl⟩ ⟨b,hb,_,h,T,ht,hT,rfl⟩
    have e : V_ a = V_ b := ZFSet.ext fun _ => ⟨fun u => dom h u,fun u => dom h.symm u⟩
    rw [← e] at hT ⊢
    have s := geq.mp ((prediction hl ha).mp hS)
    have t := geq.mp ((prediction hl ha).mp hT)
    congr 1
    by_contra hn
    exact (hp.2 S hs T ht hn).elim (t.2 S hs s.1) (s.2 T ht t.1)
  let T := fun x => if h : ∃ y, rel L p x y then h.choose else (∅ : Z)
  have he : ∀ x y, rel L p x y → T x = y := by
    intro x y h
    have ex : ∃ y, rel L p x y := ⟨y,h⟩
    unfold T
    rw [dif_pos ex]
    exact uniq _ _ _ ex.choose_spec h
  have sm : ∀ x, T x ∈ V_ L := by
    intro x
    by_cases h : ∃ y, rel L p x y
    · obtain ⟨y,hy⟩ := h
      rw [he x y hy]
      obtain ⟨a,ha,_,_,S,_,_,rfl⟩ := hy
      exact ps hl (vm.mpr ha) (mem_vonNeumann.mpr (by
        rw [rank_powerset, rank_vonNeumann]; exact hl.succ_lt ha)) _
    · simp [T,h,mem_vonNeumann,hl.pos]
  refine ⟨T, ⟨fun x _ => sm x, .conj (.imp (.neg (.ex (rf 1 0))) (.eq (.v 1) .empty))
    (.all (.imp (rf 1 0) (.eq (.v 0) (.v 2)))), ?_⟩, he⟩
  intro x hx y hy
  simp only [holds, prf, val]
  change ((¬ ∃ z ∈ V_ L, rel L p x z) → y = ∅) ∧
    (∀ z ∈ V_ L, rel L p x z → z = y) ↔ T x = y
  by_cases h : ∃ z, rel L p x z
  · obtain ⟨z,hz⟩ := h
    have m := sm x
    rw [he x z hz] at m ⊢
    exact ⟨fun q => q.2 z m hz, fun e => ⟨fun n => (n ⟨z,m,hz⟩).elim,
      fun u _ hu => (uniq x u z hu hz).trans e⟩⟩
  · simp [T,show ∀ z, ¬ rel L p x z from fun z hz => h ⟨z,hz⟩,eq_comm]

lemma hit (hl : IsSuccLimit L) (hp : orders L p) (ha : a < L) (hb : b < L)
    (hab : a < b) (hi : IsSuccLimit a) {e : Z → Z} (el : elementary L p e)
    (fix : ∀ x ∈ V_ a, e x = x) (move : e (V_ a) = V_ b)
    (hs : S ⊆ V_ a) (hn : S ≠ ∅) :
    ∃ c < a, IsSuccLimit c ∧ guess L p c (S ∩ V_ c) := by
  by_contra h
  let D : Set Z := {T | good L (guess L p) (V_ a) T}
  have hd : D.Nonempty := ⟨S,hs,hn,fun c _ hc m g => h ⟨c,vm.mp m,hc,g⟩⟩
  let T := hp.1.min D hd
  have ht : good L (guess L p) (V_ a) T := hp.1.min_mem D hd
  have mt := small ha ht.1
  have gt : guess L p a T := geq.mpr ⟨ht, fun U mu hu pr =>
    hp.1.not_lt_min D (show U ∈ D from hu) ⟨mu,mt,pr⟩⟩
  have tr := el.2 (pf 0 1) [V_ a,T] (by simp [ha,mt])
  rw [pp, pp] at tr
  change predicts L p (e (V_ a)) (e T) ↔ predicts L p (V_ a) T at tr
  rw [move, prediction hl hb, prediction hl ha] at tr
  have hh := (geq.mp (tr.mpr gt)).1.2.2 a ha hi (vm.mpr hab)
  have he : e T ∩ V_ a = T := by
    apply ZFSet.ext
    intro x
    rw [mem_inter]
    by_cases mx : x ∈ V_ a
    · have r := el.2 (.mem (.v 0) (.v 1)) [x,T] (by simp [mt,small ha (subset_vonNeumann.mpr (mem_vonNeumann.mp mx).le)])
      change e x ∈ e T ↔ x ∈ T at r
      rw [fix x mx] at r
      exact ⟨fun u => r.mp u.1,fun u => ⟨r.mpr u,mx⟩⟩
    · exact ⟨fun u => (mx u.2).elim,fun u => (mx (ht.1 u)).elim⟩
  exact hh (he.symm ▸ gt)

lemma pv {x y : Z} (hi : IsSuccLimit a) :
    pair x y ∈ V_ a ↔ x ∈ V_ a ∧ y ∈ V_ a := by
  have r : ∀ o : O, succ o < a ↔ o < a :=
    fun o => ⟨fun h => (lt_succ o).trans h, hi.succ_lt⟩
  simp only [mem_vonNeumann, pair, rank_pair, rank_singleton, max_lt_iff, r, and_self, ← and_assoc]

def diff (a : O) (j : Z → Z) :=
  ZFSet.sep (fun z => ∃ x y : Z, z = pair x y ∧ ¬ (y ∈ x ↔ y ∈ j x)) (V_ a)

lemma db {x y : Z} {j : Z → Z} :
    pair x y ∈ diff a j ↔ pair x y ∈ V_ a ∧ ¬ (y ∈ x ↔ y ∈ j x) := by
  rw [diff,mem_sep]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨u,v,e,h⟩
  obtain ⟨rfl,rfl⟩ := pair_injective e
  exact h

lemma dt (hi : IsSuccLimit a) (j : Z → Z) :
    toggle (V_ a) (diff a j) = trunc j a := by
  have h : ∀ x ∈ V_ a, ZFSet.sep (fun z => ¬ (z ∈ x ↔ pair x z ∈ diff a j)) (V_ a) =
      j x ∩ V_ a := by
    intro x hx
    apply ZFSet.ext
    intro y
    rw [mem_sep,mem_inter,db,pv hi]
    tauto
  apply ZFSet.ext
  intro z
  unfold toggle trunc graph
  rw [mem_pairSep,mem_pairSep]
  exact exists_congr fun x => and_congr_right fun hx => by dsimp only; rw [h x hx]

lemma df {j : Z → Z} (fix : ∀ x ∈ V_ a, j x = x) : diff a j = ∅ := by
  apply ZFSet.ext
  intro z
  simp only [diff,mem_sep,notMem_empty,iff_false]
  rintro ⟨hz,x,y,rfl,h⟩
  have hx : x ∈ V_ a := by
    simp only [mem_vonNeumann,pair,rank_pair,max_lt_iff,rank_singleton] at hz
    exact mem_vonNeumann.mpr ((lt_succ _).trans ((lt_succ _).trans hz.1))
  exact h (by rw [fix x hx])

lemma terms (hi : IsSuccLimit a) (ha : a < L) {e : Z → Z}
    (fix : ∀ x ∈ V_ a, e x = x) (t : Term) :
    ∀ x ∈ V_ a, evaluate L e t x = x := by
  induction t with
  | var => exact fix
  | mul u v hu hv =>
    intro x hx
    let A := V_ (succ x.rank)
    have m : A ∈ V_ a := vm.mpr (hi.succ_lt (mem_vonNeumann.mp hx))
    have sub : A ⊆ V_ a := subset_vonNeumann.mpr (mem_vonNeumann.mp m).le
    have mx : x ∈ A := mem_vonNeumann.mpr (lt_succ _)
    have eq : graph A (V_ L) (evaluate L e v) = graph A A id := by
      apply ZFSet.ext
      intro z
      unfold graph
      rw [mem_pairSep,mem_pairSep]
      refine exists_congr fun y => and_congr_right fun hy => ?_
      rw [hv y (sub hy)]
      have my := vonNeumann_subset_of_le ha.le (sub hy)
      simp [hy,my]
    rw [evaluate, application]
    rw [eq,hu (graph A A id) (ps hi m m _)]
    have ex : ∃ y, pair x y ∈ graph A A id := ⟨x, pm.mpr ⟨mx,mx,rfl⟩⟩
    rw [dif_pos ex]
    exact (pm.mp ex.choose_spec).2.2

end
end OMA_Helpers

open OMA_Helpers OMA.S_mo_229809 Order ZFSet
open scoped Classical ZFSet

theorem OMA.solution : type_of% @OMA.S_mo_229809.main := by
  intro L p hl hp
  obtain ⟨T,ht,he⟩ := build hl hp
  refine ⟨T,ht,?_⟩
  intro k a b j e hk hab hb hi _ _ cj el ce move
  have ha := hab.trans hb
  let x := k.toZFSet
  have mx : x ∈ V_ a := mem_vonNeumann.mpr (by rw [Ordinal.rank_toZFSet]; exact hk)
  have nx : x ∉ x := fun h => (lt_irrefl _) (rank_lt_of_mem h)
  have ne : diff a j ≠ ∅ := by
    have m : pair x x ∈ diff a j :=
      db.mpr ⟨(pv hi).mpr ⟨mx,mx⟩,fun h => nx (h.mpr cj.2)⟩
    intro h
    rw [h] at m
    exact notMem_empty _ m
  obtain ⟨c,hc,ic,g⟩ := hit hl hp ha hb hab hi el ce.1 move
    (S := diff a j) (fun _ h => (mem_sep.mp h).1) ne
  have sub := vonNeumann_subset_of_le hc.le
  have eq : diff a j ∩ V_ c = diff c j := by
    apply ZFSet.ext
    intro z
    rw [mem_inter,diff,diff,mem_sep,mem_sep]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  rw [eq] at g
  have kc : k < c := by
    by_contra! h
    exact (geq.mp g).1.2.1 (df fun y m => cj.1 y (vonNeumann_subset_of_le h m))
  have mc : x ∈ V_ c := mem_vonNeumann.mpr (by rw [Ordinal.rank_toZFSet]; exact kc)
  have cl := hc.trans ha
  have aux : ∀ f : Z → Z, (∀ y ∈ V_ a, f y = y) → beyondTerms L T f j c := by
    intro f fix
    have ef : trunc f c = toggle (V_ c) ∅ := by
      rw [← dt ic,df (fun y m => fix y (sub m))]
    refine ⟨ps hl (vm.mpr cl) (mem_vonNeumann.mpr (by
      rw [rank_powerset,rank_vonNeumann]; exact hl.succ_lt cl)) _, ?_, ?_⟩
    · exact he _ _ ⟨c,cl,ic,ef,_,small cl (geq.mp g).1.1,
        (prediction hl cl).mpr g,(dt ic j).symm⟩
    · intro t h
      have m : pair x (j x ∩ V_ c) ∈ trunc j c :=
        pm.mpr ⟨mc,mem_powerset.mpr (fun _ u => (mem_inter.mp u).2),rfl⟩
      rw [← h] at m
      have r : j x ∩ V_ c = evaluate L f t x ∩ V_ c := (pm.mp m).2.2
      rw [terms hi ha fix t x mx] at r
      have u : x ∈ j x ∩ V_ c := mem_inter.mpr ⟨cj.2,mc⟩
      rw [r] at u
      exact nx (mem_inter.mp u).1
  exact ⟨c,ic,kc,hc,aux e ce.1,aux id (fun _ _ => rfl)⟩
