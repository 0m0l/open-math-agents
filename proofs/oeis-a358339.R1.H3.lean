import OMAReductions.R_oeis_a358339_R1
import Mathlib

/-!
# Strict growth of three-ply rook mate orbits

We enlarge the board while keeping a winning White move. Orient the
reply using the two-ply classification and add a file at the end
farther from the black king, breaking a tie toward the left. Add a
rank at the top. A mate in one on the larger board would also work
on the smaller board. The black king determines the two added edges
after enlargement, so deleting them recovers the smaller orbit. The
larger board has a three-ply position with its rook on a deleted edge.

The registered zero-ply classification is due to @mbilenko03.
The one- and two-ply geometry below is shared with the preceding OMA
steps. OEIS A358339 states the general monotonicity conjecture.

https://oeis.org/A358339
https://github.com/lefttosolve2/open-math-agents/pull/193858
https://github.com/lefttosolve2/open-math-agents/pull/256512
https://github.com/lefttosolve2/open-math-agents/pull/256594
-/

/-! The first ply and the action of board symmetries on white moves. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1
abbrev Sq := ℤ × ℤ

theorem end_legal {n : ℕ} {p : Pos} {w r : Sq} (h : Legal n p)
    (m : WMove n p.wk p.wr p.bk w r) : Legal n ⟨w,r,p.bk,false⟩ := by
  obtain ⟨wk,wr,bk,kw,rb,kb,sep,_⟩ := h
  rcases m with ⟨rfl,on,_,a,b,c⟩ | ⟨rfl,on,a,b,_⟩
  · exact legal_btm on wr bk a rb b c
  · exact legal_btm wk on bk a.symm b kb sep

theorem one {n : ℕ} {p : Pos} : HasDTM n 1 p ↔ Legal n p ∧ p.wtm = true ∧
    ∃ w r, WMove n p.wk p.wr p.bk w r ∧ HasDTM n 0 ⟨w,r,p.bk,false⟩ := by
  constructor
  · rintro ⟨leg,m,_⟩
    change MateIn n 1 p at m
    cases turn : p.wtm with
    | false =>
      simp only [MateIn,turn,Bool.false_eq_true,ite_false] at m
      obtain ⟨b,mv,_⟩ := m.1
      exact False.elim ((m.2 b mv).2.1 trivial)
    | true =>
      change (if p.wtm then _ else _) at m
      rw [if_pos turn] at m
      obtain ⟨w,r,mv,mate⟩ := m
      exact ⟨leg,rfl,w,r,mv,(hasDTM_zero_iff _ _).mpr ⟨end_legal leg mv,mate⟩⟩
  · rintro ⟨leg,turn,w,r,mv,mate⟩
    refine ⟨leg,?_,?_⟩
    · change MateIn n 1 p
      simp only [MateIn,turn,ite_true]
      exact ⟨w,r,mv,((hasDTM_zero_iff _ _).mp mate).2⟩
    · intro j hj
      by_contra! no
      have z : j=0 := by omega
      subst j
      exact ((mateIn_zero_iff _ _).mp hj).1 turn

private theorem same_ray {q d e : Sq} {k l : ℕ}
    (hd : d∈dirs) (he : e∈dirs) (hk : 1≤k) (hl : 1≤l)
    (eq : (q.1+(k:ℤ)*d.1,q.2+(k:ℤ)*d.2)=(q.1+(l:ℤ)*e.1,q.2+(l:ℤ)*e.2)) :
    d=e ∧ k=l := by
  have directions {v : Sq} (h : v∈dirs) : v=(1,0) ∨ v=(-1,0) ∨ v=(0,1) ∨ v=(0,-1) := by
    simpa [dirs] using h
  rcases directions hd with rfl|rfl|rfl|rfl <;>
    rcases directions he with rfl|rfl|rfl|rfl <;>
    simp at eq ⊢ <;> omega

theorem two_blocks {w b q s : Sq} : Slide (fun x => x=w ∨ x=b) q s ↔
    Attacked w q s ∧ Attacked b q s := by
  constructor
  · rintro ⟨d,hd,k,hk,eq,gap⟩
    exact ⟨⟨d,hd,k,hk,eq,fun j h1 h2 h => gap j h1 h2 (Or.inl h)⟩,
      ⟨d,hd,k,hk,eq,fun j h1 h2 h => gap j h1 h2 (Or.inr h)⟩⟩
  · rintro ⟨⟨d,hd,k,hk,eq,g1⟩,⟨e,he,l,hl,eq',g2⟩⟩
    obtain ⟨rfl,rfl⟩ := same_ray hd he hk hl (eq.symm.trans eq')
    exact ⟨_,he,_,hl,eq',fun j a z => not_or.mpr ⟨g1 j a z,g2 j a z⟩⟩

theorem move_d4 (n : ℕ) (i : Fin 8) (wk wr bk w r : Sq) :
    WMove n wk wr bk w r ↔ WMove n (d4Apply n i wk) (d4Apply n i wr)
      (d4Apply n i bk) (d4Apply n i w) (d4Apply n i r) := by
  simp only [WMove,two_blocks,ne_eq,(d4_inj n i).eq_iff,onBoard_d4,←attacked_d4_iff]
  simp only [kadj_d4]

end RookOne

/-! The free choice of the rook's starting rank after normalizing the mating edge. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1
structure Bottom (n : ℕ) (q : Pos) : Prop where
  mate : HasDTM n 0 q
  rook : q.wr.2 = 0
  black : q.bk.2 = 0

def raised (q : Pos) (z : ℤ) : Pos := ⟨q.wk,(q.wr.1,z),q.bk,true⟩

theorem normalize {n : ℕ} {q : Pos} (mq : HasDTM n 0 q) :
    ∃ i : Fin 8, Bottom n (mapPos n i q) := by
  rcases mate_on_edge mq with ⟨rw',hb|hb⟩ | ⟨rw',hb|hb⟩
  · exact ⟨0,(hasDTM_zero_mapPos n 0 q).mp mq,by simpa [mapPos,d4Apply] using rw'.trans hb,by simpa [mapPos,d4Apply] using hb⟩
  · exact ⟨2,(hasDTM_zero_mapPos n 2 q).mp mq,by simp [mapPos,d4Apply,rw',hb],by simp [mapPos,d4Apply,hb]⟩
  · exact ⟨4,(hasDTM_zero_mapPos n 4 q).mp mq,by simpa [mapPos,d4Apply] using rw'.trans hb,by simpa [mapPos,d4Apply] using hb⟩
  · exact ⟨6,(hasDTM_zero_mapPos n 6 q).mp mq,by simp [mapPos,d4Apply,rw',hb],by simp [mapPos,d4Apply,hb]⟩

private theorem row_threat {wk wr bk : Sq} (row : wr.2=bk.2) (away : wk.2≠wr.2) (ne : wr≠bk) :
    Attacked wk wr bk := by
  have nx : wr.1≠bk.1 := fun h => ne (Prod.ext h row)
  rcases lt_or_gt_of_ne nx with lt|gt
  · exact attacked_row_right row lt fun _ _ _ h => by have e := congrArg Prod.snd h; exact away e
  · exact attacked_row_left row gt fun _ _ _ h => by have e := congrArg Prod.snd h; exact away e

theorem raised_mate {n : ℕ} {q : Pos} (hn : 3≤n) (bottom : Bottom n q)
    {z : ℤ} (lo : 0<z) (hi : z<n) : HasDTM n 1 (raised q z) := by
  obtain ⟨ky,near,far,_⟩ := bottom_shape hn bottom.mate bottom.rook bottom.black
  obtain ⟨qw,qr,qb,kw,_,kb,apart,_⟩ := bottom.mate.1
  have rb : q.wr.1≠q.bk.1 := by intro h; simp [h] at far
  have rk : q.wr.1≠q.wk.1 := by intro h; rw [h] at far; omega
  have qrx := ((onBoard_cast _ _).mp qr)
  have on : OnBoard n (q.wr.1,z) := (onBoard_cast _ _).mpr ⟨qrx.1,qrx.2.1,lo.le,hi⟩
  have wt : q.wtm=false := Bool.eq_false_iff.mpr (((mateIn_zero_iff _ _).mp bottom.mate.2.1).1)
  apply one.mpr
  refine ⟨⟨qw,on,qb,fun h => by have e := congrArg Prod.fst h; exact rk e.symm,fun h => by have e := congrArg Prod.fst h; exact rb e,
        kb,apart,fun _ => not_attacked_skew rb (by change z≠q.bk.2; rw [bottom.black]; omega)⟩,
      rfl,q.wk,q.wr,Or.inr ⟨rfl,qr,kw.symm,fun h => by have e := congrArg Prod.fst h; exact rb e,?_⟩,?_⟩
  · apply two_blocks.mpr
    have down : q.wr.2<z := bottom.rook ▸ lo
    exact ⟨attacked_col_down rfl down (fun _ _ _ h => by have e := congrArg Prod.fst h; exact rk e.symm),
      attacked_col_down rfl down (fun _ _ _ h => by have e := congrArg Prod.fst h; exact rb e.symm)⟩
  · have e : (⟨q.wk,q.wr,q.bk,false⟩ : Pos)=q := pos_ext rfl rfl rfl wt.symm
    exact e.symm ▸ bottom.mate

theorem origin {n : ℕ} {q p : Pos} (hn : 3≤n) (bot : Bottom n q)
    (leg : Legal n p) (turn : p.wtm=true) (bk : q.bk=p.bk)
    (mv : WMove n p.wk p.wr p.bk q.wk q.wr) :
    0<p.wr.2 ∧ p.wr.2<n ∧ p=raised q p.wr.2 := by
  obtain ⟨ky,_,_,_⟩ := bottom_shape hn bot.mate bot.rook bot.black
  obtain ⟨_,rr,_,_,rb,_,_,safe⟩ := leg
  have bounds := (onBoard_cast _ _).mp rr
  have black : p.bk.2=0 := bk ▸ bot.black
  rcases mv with ⟨hold,_,adj,_,_,_⟩ | ⟨hold,_,_,_,slide⟩
  · have ydiff := ((kadj_iff _ _).mp adj).2.2
    have zero : p.wr.2=0 := hold ▸ bot.rook
    exact False.elim <| safe turn (row_threat (zero.trans black.symm) (by rw [abs_le] at ydiff; omega) rb)
  · have pos : 0<p.wr.2 := by
      by_contra! h
      have zero : p.wr.2=0 := by omega
      apply safe turn
      apply row_threat (zero.trans black.symm) _ rb
      rw [←hold,ky,zero]; decide
    have col : p.wr.1=q.wr.1 := by
      rcases attacked_aligned (two_blocks.mp slide).1 with same|same
      · exact same
      · have := bot.rook; omega
    exact ⟨pos,bounds.2.2.2,pos_ext hold.symm (Prod.ext col rfl) bk.symm turn⟩

end RookOne

/-! Orbit invariance and recovery of the terminal position and starting rank. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1

theorem image_of_orbit {n : ℕ} {p q : Pos} (eq : orbit n p=orbit n q) :
    ∃ i : Fin 8, mapPos n i p=q := by
  have mem : q∈orbit n q := equivPos_refl n q
  rwa [←eq] at mem

theorem decompose {n : ℕ} {p : Pos} (hn : 3≤n) (p1 : HasDTM n 1 p) :
    ∃ (q : Pos) (z : ℤ), Bottom n q ∧ 0<z ∧ z<n ∧ orbit n p=orbit n (raised q z) := by
  obtain ⟨leg,turn,w,r,mv,mate⟩ := one.mp p1
  let q : Pos := ⟨w,r,p.bk,false⟩
  obtain ⟨i,bottom⟩ := normalize (q:=q) mate
  have eqbk : (mapPos n i q).bk=(mapPos n i p).bk := rfl
  have moved := (move_d4 n i _ _ _ _ _).mp mv
  obtain ⟨lo,hi,eq⟩ := origin hn bottom ((legal_d4 _ _ _).mp leg) turn eqbk moved
  exact ⟨_,_,bottom,lo,hi,by rw [←eq,orbit_mapPos]⟩
end RookOne

/-! A distance of two plies means Black has a move and every reply hands White a mate in one. -/
namespace RookTwo
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne
abbrev Sq := ℤ × ℤ

theorem symmetric (a b : Sq) : KAdj a b ↔ KAdj b a := by
  rw [kadj_iff,kadj_iff,abs_sub_comm a.1,abs_sub_comm a.2,ne_comm]

private theorem no_black_one {n : ℕ} {p : Pos} (turn : p.wtm=false) : ¬ MateIn n 1 p := by
  intro h
  simp only [MateIn,turn,Bool.false_eq_true,ite_false] at h
  obtain ⟨b,mv,_⟩ := h.1
  exact (h.2 b mv).2.1 trivial

private theorem after_black {n : ℕ} {p : Pos} {b : Sq} (leg : Legal n p)
    (m : BMove n p.wk p.wr p.bk b) (nc : b≠p.wr) : Legal n ⟨p.wk,p.wr,b,true⟩ := by
  obtain ⟨ow,orr,_,kw,_,_,_,_⟩ := leg
  obtain ⟨on,_,ne,apart,safe⟩ := m
  exact ⟨ow,orr,on,kw,nc.symm,ne.symm,fun h => apart ((symmetric _ _).mp h),
    fun _ => safe.resolve_left nc⟩

theorem two {n : ℕ} {p : Pos} : HasDTM n 2 p ↔ Legal n p ∧ p.wtm=false ∧
    (∃ b, BMove n p.wk p.wr p.bk b) ∧
    ∀ b, BMove n p.wk p.wr p.bk b → b≠p.wr ∧ HasDTM n 1 ⟨p.wk,p.wr,b,true⟩ := by
  constructor
  · rintro ⟨leg,m,_⟩
    change MateIn n 2 p at m
    cases turn : p.wtm with
    | true =>
      change (if p.wtm then _ else _) at m
      rw [if_pos turn] at m
      obtain ⟨w,r,_,bad⟩ := m
      exact False.elim (no_black_one (p:=⟨w,r,p.bk,false⟩) rfl bad)
    | false =>
      change (if p.wtm then _ else _) at m
      simp only [turn,Bool.false_eq_true,ite_false] at m
      obtain ⟨b,hb,_⟩ := m.1
      refine ⟨leg,rfl,⟨b,hb⟩,?_⟩
      intro u hu
      obtain ⟨nc,win⟩ := m.2 u hu
      refine ⟨nc,after_black leg hu nc,win,?_⟩
      intro j hj
      by_contra! h
      have : j=0 := by omega
      subst j
      exact ((mateIn_zero_iff _ _).mp hj).1 rfl
  · rintro ⟨leg,turn,⟨b,hb⟩,all⟩
    refine ⟨leg,?_,?_⟩
    · change MateIn n 2 p
      change (if p.wtm then _ else _)
      simp only [turn,Bool.false_eq_true,ite_false]
      exact ⟨⟨b,hb,(all b hb).1⟩,fun c hc => ⟨(all c hc).1,(all c hc).2.2.1⟩⟩
    · intro j hj
      by_contra! h
      have cases' : j=0 ∨ j=1 := by omega
      rcases cases' with rfl|rfl
      · exact ((mateIn_zero_iff _ _).mp hj).2.2 ⟨b,hb⟩
      · exact no_black_one turn hj

theorem one_map {n : ℕ} {p : Pos} (i : Fin 8) (h : HasDTM n 1 p) : HasDTM n 1 (mapPos n i p) := by
  obtain ⟨leg,turn,w,r,mv,win⟩ := one.mp h
  exact one.mpr ⟨(legal_d4 n i p).mp leg,turn,_,_,(move_d4 n i _ _ _ _ _).mp mv,
    (hasDTM_zero_mapPos n i _).mp win⟩

theorem two_map {n : ℕ} {p : Pos} (i : Fin 8) (h : HasDTM n 2 p) : HasDTM n 2 (mapPos n i p) := by
  obtain ⟨leg,turn,ex,all⟩ := two.mp h
  refine two.mpr ⟨(legal_d4 _ _ _).mp leg,turn,(exists_bmove_d4 _ _ _ _ _).mp ex,?_⟩
  intro c hc
  let j : Fin 8 := match i.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7
  have pre : BMove n p.wk p.wr p.bk (d4Apply n j c) := by
    have x := bmove_d4 n j _ _ _ _ hc
    change BMove n (d4Apply n j (d4Apply n i p.wk)) (d4Apply n j (d4Apply n i p.wr))
      (d4Apply n j (d4Apply n i p.bk)) _ at x
    have inv (s : Sq) : d4Apply n j (d4Apply n i s)=s := d4_inv_apply n i s
    rw [inv,inv,inv] at x
    exact x
  obtain ⟨nc,win⟩ := all _ pre
  have undo : d4Apply n i (d4Apply n j c)=c := by
    fin_cases i <;> apply Prod.ext <;> simp [j,d4Apply]
  refine ⟨fun e => nc ?_,?_⟩
  · change c=d4Apply n i p.wr at e
    rw [e]; exact d4_inv_apply _ _ _
  · have y := one_map i win
    change HasDTM n 1 ⟨_,_,d4Apply n i (d4Apply n j c),true⟩ at y
    rw [undo] at y
    exact y

theorem one_near {n : ℕ} {p : Pos} (hn : 3≤n) (hm : HasDTM n 1 p)
    (height : p.wk.2=2) (zero : p.bk.2=0) :
    |p.wk.1-p.bk.1|≤1 ∧ (p.wk.1=p.bk.1 ∨ p.bk.1=0 ∨ p.bk.1=(n:ℤ)-1) := by
  obtain ⟨q,z,b,_,_,eq⟩ := decompose hn hm
  obtain ⟨i,id⟩ := image_of_orbit eq.symm
  obtain ⟨ky,near,_,shape⟩ := bottom_shape hn b.mate b.rook b.black
  have kx := congrArg (fun x : Pos => x.wk.1) id
  have bx := congrArg (fun x : Pos => x.bk.1) id
  have k := congrArg (fun x : Pos => x.wk.2) id
  have g := congrArg (fun x : Pos => x.bk.2) id
  rw [abs_le] at near ⊢
  have byq := b.black
  fin_cases i <;> simp [mapPos,raised,d4Apply] at kx bx k g <;> omega
end RookTwo

/-! Three canonical families, oriented by the only legal move of the black king. -/
namespace RookTwo
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne

def pos (x u v z : ℤ) : Pos := ⟨(u,2),(v,z),(x-1,0),false⟩
structure Base (n : ℕ) (x u v z : ℤ) : Prop where
  xlo : 1≤x
  xhi : x<n
  vlo : 0≤v
  vhi : v<n
  zlo : 1≤z
  zhi : z<n
  far : 2≤|v-x|
  king : u=x ∨ x=(n:ℤ)-1 ∧ u=x-1

def Shape (n : ℕ) (x u v z : ℤ) : Prop :=
  (x=1 ∧ u=1 ∧ 3≤v ∧ v<n ∧ 1≤z ∧ z<n) ∨
  (2≤x ∧ x<n ∧ u=x ∧ v=x-2 ∧ 2≤z ∧ z<n) ∨
  (x=(n:ℤ)-1 ∧ u=x-1 ∧ v=x-2 ∧ 1≤z ∧ z<n)

theorem far_split {x v : ℤ} (f : 2≤|v-x|) : v≤x-2 ∨ x+2≤v := by
  by_cases l : v≤x
  · rw [abs_of_nonpos (by omega)] at f; omega
  · rw [abs_of_nonneg (by omega)] at f; omega

theorem base_of_shape {n : ℕ} {x u v z : ℤ} (hn : 3≤n) (h : Shape n x u v z) :
    Base n x u v z := by
  rcases h with ⟨rfl,rfl,a,b,c,d⟩ | ⟨a,b,rfl,rfl,c,d⟩ | ⟨rfl,rfl,rfl,c,d⟩
  · exact ⟨by decide,by omega,by omega,b,c,d,by rw [abs_of_nonneg (by omega)]; omega,Or.inl rfl⟩
  · exact ⟨by omega,b,by omega,by omega,by omega,d,by simp,Or.inl rfl⟩
  · exact ⟨by omega,by omega,by omega,by omega,c,d,by simp,Or.inr ⟨rfl,rfl⟩⟩

theorem forced {n : ℕ} {x u v z : ℤ} (hn : 3≤n) (b : Base n x u v z)
    (win : HasDTM n 2 (pos x u v z)) : Shape n x u v z := by
  obtain ⟨xl,xh,vl,vh,zl,zh,far,king⟩ := b
  have gap := far_split far
  have all := (two.mp win).2.2.2
  by_cases left : x=1
  · exact Or.inl ⟨left,by omega,by omega,vh,zl,zh⟩
  have xl2 : 2≤x := by omega
  have file : v=x-2 := by
    by_contra ne
    have mv : BMove n (u,2) (v,z) (x-1,0) (x-2,0) := by
      refine ⟨?_,?_,?_,?_,Or.inr (not_attacked_skew ne (by change z≠0; omega))⟩
      · simp [OnBoard]; omega
      · simp [KAdj,Prod.mk.injEq]
      · intro e; have := congrArg Prod.snd e; norm_num at this
      · simp [KAdj]
    have good := (all (x-2,0) mv).2
    obtain ⟨near,pin⟩ := one_near hn good rfl rfl
    change |u-(x-2)|≤1 at near
    change u=x-2 ∨ x-2=0 ∨ x-2=(n:ℤ)-1 at pin
    rw [abs_le] at near
    omega
  rcases king with k|⟨edge,k⟩
  · refine Or.inr (Or.inl ⟨xl2,xh,k,file,?_,zh⟩)
    by_contra! low
    have z1 : z=1 := by omega
    have cap : BMove n (u,2) (v,z) (x-1,0) (v,z) := by
      refine ⟨?_,?_,?_,?_,Or.inl rfl⟩
      · simp [OnBoard]; omega
      · simp [KAdj,Prod.mk.injEq,file,z1]
      · intro e; have := congrArg Prod.snd e; change z=2 at this; omega
      · simp [KAdj,k,file,abs_le]
    exact (all (v,z) cap).1 rfl
  · exact Or.inr (Or.inr ⟨edge,k,file,zl,zh⟩)

theorem unique_move {n : ℕ} {x u v z : ℤ} (s : Shape n x u v z) {c : Sq}
    (mv : BMove n (u,2) (v,z) (x-1,0) c) : c=(x,0) := by
  obtain ⟨on,adj,_,apart,rook⟩ := mv
  rw [onBoard_cast] at on
  rcases c with ⟨a,b⟩
  have adj' := (kadj_iff _ _).mp adj
  have dx : |x-1-a|≤1 := adj'.2.1
  have dy : |0-b|≤1 := adj'.2.2
  have change_sq : a≠x-1 ∨ b≠0 := by
    by_contra! e
    exact adj'.1 (Prod.ext e.1.symm e.2.symm)
  have outside : b≠1 ∨ a<u-1 ∨ u+1<a := by
    by_contra! e
    apply apart
    refine (kadj_iff _ _).mpr ⟨?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
    · intro h
      have h' : b=2 := congrArg Prod.snd h
      omega
    · change -1≤a-u ∧ a-u≤1
      omega
    · change -1≤b-2 ∧ b-2≤1
      omega
  rw [abs_le] at dx dy
  have cut (same : a=v) (low : b<z) (clear : u≠v) : False := by
    rcases rook with cap|safe
    · have e := congrArg Prod.snd cap; change b=z at e; omega
    · apply safe
      exact attacked_col_down same.symm low (fun _ _ _ e => by have h := congrArg Prod.fst e; exact clear h)
  have unblocked : a≠v ∨ z≤b ∨ u=v := by
    by_contra! e
    exact cut e.1 e.2.1 e.2.2
  change 0≤a ∧ a<(n:ℤ) ∧ 0≤b ∧ b<(n:ℤ) at on
  apply Prod.ext <;> dsimp
  all_goals rcases s with h|h|h <;> omega

theorem forward_move {n : ℕ} {x u v z : ℤ} (b : Base n x u v z) (hn : 3≤n) :
    BMove n (u,2) (v,z) (x-1,0) (x,0) := by
  obtain ⟨xl,xh,vl,vh,zl,zh,far,king⟩ := b
  have gap := far_split far
  refine ⟨?_,?_,?_,?_,Or.inr (not_attacked_skew (by change v≠x; omega) (by change z≠0; omega))⟩
  · simp [OnBoard]; omega
  · simp [KAdj,Prod.mk.injEq]
  · intro e; have := congrArg Prod.snd e; norm_num at this
  · simp [KAdj]

theorem after {n : ℕ} {x u v z : ℤ} (hn : 3≤n) (b : Base n x u v z) :
    HasDTM n 1 ⟨(u,2),(v,z),(x,0),true⟩ := by
  obtain ⟨xl,xh,vl,vh,zl,zh,far,king⟩ := b
  let q : Pos := ⟨(u,2),(v,0),(x,0),false⟩
  have m : HasDTM n 0 q := by
    rcases king with rfl|⟨edge,off⟩
    · exact straight_bottom_hasDTM n hn _ _ (by omega) xh vl vh far
    · have g := far_split far
      have a := offset_left_hasDTM n hn ((n:ℤ)-1-v) (by omega) (by omega)
      have eq : mapPos n 1 ⟨(1,2),((n:ℤ)-1-v,0),(0,0),false⟩=q := by
        apply pos_ext <;> simp [q,mapPos,d4Apply,Prod.mk.injEq] <;> omega
      exact eq ▸ (hasDTM_zero_mapPos _ 1 _).mp a
  exact raised_mate hn (q:=q) ⟨m,rfl,rfl⟩ (by omega) zh

theorem wins {n : ℕ} {x u v z : ℤ} (hn : 3≤n) (s : Shape n x u v z) :
    HasDTM n 2 (pos x u v z) := by
  have b := base_of_shape hn s
  have mv := forward_move b hn
  refine two.mpr ⟨?_,rfl,⟨_,mv⟩,?_⟩
  · obtain ⟨xl,xh,vl,vh,zl,zh,far,king⟩ := b
    have gap := far_split far
    apply legal_btm
    · simp [OnBoard]; omega
    · simp [OnBoard]; omega
    · simp [OnBoard]; omega
    · simp [Prod.mk.injEq]; omega
    · simp [Prod.mk.injEq]; omega
    · simp [Prod.mk.injEq]
    · simp [KAdj]
  · intro c hc
    obtain rfl := unique_move s hc
    exact ⟨by intro e; have t := congrArg Prod.snd e; change 0=z at t; have := b.zlo; omega,after hn b⟩
end RookTwo

/-! Every two-ply orbit has exactly one representative in the three families. -/
namespace RookTwo
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne
def Rep (n : ℕ) (p : Pos) : Prop := ∃ x u v z, Shape n x u v z ∧ orbit n p=orbit n (pos x u v z)

private theorem rep_of_same {n : ℕ} {p q : Pos} (e : orbit n p=orbit n q) (r : Rep n q) : Rep n p := by
  obtain ⟨x,u,v,z,s,h⟩ := r
  exact ⟨x,u,v,z,s,e.trans h⟩

private theorem leftward {n : ℕ} {p q : Pos} {z : ℤ} (hn : 3≤n) (hp : HasDTM n 2 p)
    (b : Bottom n q) (lo : 0<z) (hi : z<n) (wk : p.wk=q.wk) (wr : p.wr=(q.wr.1,z))
    (by' : p.bk.2=0) (toward : p.bk.1=q.bk.1-1) : Rep n p := by
  obtain ⟨ky,_,far,shape⟩ := bottom_shape hn b.mate b.rook b.black
  have newb := (onBoard_cast _ _).mp b.mate.1.2.2.1
  have newr := (onBoard_cast _ _).mp b.mate.1.2.1
  have old := (onBoard_cast _ _).mp hp.1.2.2.1
  have xl : 1≤q.bk.1 := by omega
  have base : Base n q.bk.1 q.wk.1 q.wr.1 z :=
    ⟨xl,newb.2.1,newr.1,newr.2.1,by omega,hi,far,by omega⟩
  have eq : p=pos q.bk.1 q.wk.1 q.wr.1 z := pos_ext (wk.trans (Prod.ext rfl ky)) wr
    (Prod.ext toward by') (two.mp hp).2.1
  exact ⟨_,_,_,_,forced hn base (eq ▸ hp),congrArg _ eq⟩

theorem represented {n : ℕ} {p : Pos} (hn : 3≤n) (win : HasDTM n 2 p) : Rep n p := by
  obtain ⟨c,move⟩ := (two.mp win).2.2.1
  obtain ⟨q,z,b,lo,hi,eq⟩ := decompose hn (((two.mp win).2.2.2 c move).2)
  obtain ⟨i,rot⟩ := image_of_orbit eq
  let P := mapPos n i p
  have hp : HasDTM n 2 P := two_map i win
  have raw_wk := congrArg Pos.wk rot
  have w : P.wk=q.wk := raw_wk
  have raw_wr := congrArg Pos.wr rot
  have r : P.wr=(q.wr.1,z) := raw_wr
  have raw_bk := congrArg Pos.bk rot
  have c' : d4Apply n i c=q.bk := raw_bk
  have mv := bmove_d4 n i _ _ _ _ move
  rw [c'] at mv
  obtain ⟨ky,_,_,shape⟩ := bottom_shape hn b.mate b.rook b.black
  have old := (onBoard_cast _ _).mp hp.1.2.2.1
  have adj : KAdj P.bk q.bk := mv.2.1
  obtain ⟨ne,dx,dy⟩ := (kadj_iff _ _).mp adj
  have nk : ¬KAdj P.wk P.bk := hp.1.2.2.2.2.2.2.1
  have sep := hp.1.2.2.2.2.2.1
  rw [kadj_iff] at nk
  have y := b.black
  have wy : P.wk.2=q.wk.2 := congrArg Prod.snd w
  have wx : P.wk.1=q.wk.1 := congrArg Prod.fst w
  rw [abs_le] at dx dy
  have y0 : P.bk.2=0 := by
    by_contra bad
    apply nk
    exact ⟨sep,abs_le.mpr (by omega),abs_le.mpr (by omega)⟩
  have split : P.bk.1=q.bk.1-1 ∨ P.bk.1=q.bk.1+1 := by
    have nx : P.bk.1≠q.bk.1 := fun ex => ne (Prod.ext ex (y0.trans y.symm))
    omega
  apply rep_of_same (orbit_mapPos n i p).symm
  rcases split with left|right
  · exact leftward hn hp b lo hi w r y0 left
  · apply rep_of_same (orbit_mapPos n 1 P).symm
    let q' := mapPos n 1 q
    have b' : Bottom n q' := ⟨(hasDTM_zero_mapPos n 1 q).mp b.mate,b.rook,b.black⟩
    apply leftward hn (two_map 1 hp) b' lo hi
    · exact congrArg (d4Apply n 1) w
    · change d4Apply n 1 P.wr=_
      rw [r]; rfl
    · exact y0
    · change (n:ℤ)-1-P.bk.1=(n:ℤ)-1-q.bk.1-1
      omega
end RookTwo

namespace RookThree
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne RookTwo
abbrev Square := ℤ × ℤ
def tr (t a : Square) : Square := (a.1+t.1,a.2+t.2)
def liftPos (t : Square) (p : Pos) : Pos := ⟨tr t p.wk,tr t p.wr,tr t p.bk,p.wtm⟩
def Bits (t : Square) := 0≤t.1 ∧ t.1≤1 ∧ 0≤t.2 ∧ t.2≤1

theorem tr_inj {t a b : Square} : tr t a=tr t b ↔ a=b := by
  cases a; cases b; simp [tr,Prod.mk.injEq]

theorem tr_adj {t a b : Square} : KAdj (tr t a) (tr t b) ↔ KAdj a b := by
  cases a; cases b; simp [KAdj,tr,Prod.mk.injEq]

theorem slide_tr (t : Square) (P Q : Square → Prop)
    (h : ∀ a, Q (tr t a) ↔ P a) (q b : Square) :
    Slide P q b ↔ Slide Q (tr t q) (tr t b) := by
  have ray (d : Square) (k : ℕ) :
      tr t (q.1+k*d.1,q.2+k*d.2)=((tr t q).1+k*d.1,(tr t q).2+k*d.2) := by
    apply Prod.ext <;> dsimp [tr] <;> ring
  constructor
  · rintro ⟨d,hd,k,hk,e,c⟩
    refine ⟨d,hd,k,hk,(congrArg (tr t) e).trans (ray d k),?_⟩
    intro j lo hi bad
    rw [←ray] at bad
    exact c j lo hi ((h _).mp bad)
  · rintro ⟨d,hd,k,hk,e,c⟩
    refine ⟨d,hd,k,hk,tr_inj.mp (e.trans (ray d k).symm),?_⟩
    intro j lo hi bad
    apply c j lo hi
    rw [←ray]; exact (h _).mpr bad

theorem attack_tr (t w r b : Square) :
    Attacked w r b ↔ Attacked (tr t w) (tr t r) (tr t b) :=
  slide_tr t (·=w) (·=tr t w) (fun _ => tr_inj) r b

theorem on_tr {n : ℕ} {a t : Square} (bt : Bits t) (h : OnBoard n a) :
    OnBoard (n+1) (tr t a) := by
  rw [onBoard_cast] at h ⊢
  dsimp [tr]; rcases bt with ⟨_,_,_,_⟩; omega

theorem legal_tr {n : ℕ} {p : Pos} {t : Square} (bt : Bits t) (h : Legal n p) :
    Legal (n+1) (liftPos t p) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := h
  exact ⟨on_tr bt a,on_tr bt b,on_tr bt c,fun v => d (tr_inj.mp v),
    fun v => e (tr_inj.mp v),fun v => f (tr_inj.mp v),fun v => g (tr_adj.mp v),
    fun wt v => h wt ((attack_tr _ _ _ _).mpr v)⟩

theorem move_tr {n : ℕ} {w r b w' r' t : Square} (bt : Bits t) (m : WMove n w r b w' r') :
    WMove (n+1) (tr t w) (tr t r) (tr t b) (tr t w') (tr t r') := by
  rcases m with ⟨e,onb,adj,dr,db,far⟩ | ⟨e,onb,dw,db,slide⟩
  · exact Or.inl ⟨congrArg _ e,on_tr bt onb,tr_adj.mpr adj,mt tr_inj.mp dr,mt tr_inj.mp db,mt tr_adj.mp far⟩
  · refine Or.inr ⟨congrArg _ e,on_tr bt onb,mt tr_inj.mp dw,mt tr_inj.mp db,?_⟩
    exact (slide_tr t _ _ (fun a => or_congr tr_inj tr_inj) r r').mp slide

theorem map_lift (n : ℕ) (i : Fin 8) (t : Square) (p : Pos) :
    mapPos (n+1) i (liftPos t p)=liftPos (d4Apply 2 i t) (mapPos n i p) := by
  fin_cases i <;> apply pos_ext <;> simp [mapPos,liftPos,tr,d4Apply,Prod.mk.injEq] <;> omega

def pad (n : ℕ) (b : ℤ) : ℤ := if 2*b < (n:ℤ)-1 then 0 else 1
theorem keep_shape {n : ℕ} {x u v z : ℤ} (hn : 3≤n) (s : Shape n x u v z) :
    Shape (n+1) (x+pad n (x-1)) (u+pad n (x-1)) (v+pad n (x-1)) z := by
  rcases s with h|h|h
  · left; simp only [pad,Nat.cast_add,Nat.cast_one]; split <;> omega
  · right; left; simp only [pad,Nat.cast_add,Nat.cast_one]; split <;> omega
  · right; right; simp only [pad,Nat.cast_add,Nat.cast_one]; split <;> omega
def undo (n : ℕ) (b : ℤ) : ℤ := if (n:ℤ)<2*b then 1 else 0
theorem undo_pad (n : ℕ) (b : ℤ) :
    undo n (b+pad n b)=pad n b ∧ 2*(b+pad n b) ≠ (n:ℤ) := by
  simp only [pad,undo]; split <;> split <;> omega

theorem pad_bits {n : ℕ} (b : ℤ) : Bits (pad n b,0) := by
  unfold Bits pad; split <;> norm_num

end RookThree

namespace RookThree
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne RookTwo

theorem bits_d4 (i : Fin 8) {t : Square} (ht : Bits t) : Bits (d4Apply 2 i t) := by
  rcases ht with ⟨_,_,_,_⟩
  fin_cases i <;> simp [Bits,d4Apply] <;> omega

private theorem bottom_one {n : ℕ} (hn : 3≤n) (x u v z : ℤ)
    (onx : 0≤x ∧ x<n) (onv : 0≤v ∧ v<n) (hz : 0<z ∧ z<n) (gap : 2≤|v-x|)
    (king : u=x ∨ x=0 ∧ u=1 ∨ x=(n:ℤ)-1 ∧ u=(n:ℤ)-2) :
    HasDTM n 1 ⟨(u,2),(v,z),(x,0),true⟩ := by
  let q : Pos := ⟨(u,2),(v,0),(x,0),false⟩
  have m : HasDTM n 0 q := by
    rcases king with e | ⟨bx,w⟩ | ⟨bx,w⟩
    · subst u; exact straight_bottom_hasDTM n hn _ _ onx.1 onx.2 onv.1 onv.2 gap
    · subst x; subst u
      have far := far_split gap
      exact offset_left_hasDTM n hn _ (by omega) onv.2
    · have far := far_split gap
      have g := offset_left_hasDTM n hn ((n:ℤ)-1-v) (by omega) (by omega)
      have eq : mapPos n 1 ⟨(1,2),((n:ℤ)-1-v,0),(0,0),false⟩=q := by
        apply pos_ext <;> simp [q,mapPos,d4Apply,Prod.mk.injEq] <;> omega
      exact eq ▸ (hasDTM_zero_mapPos _ 1 _).mp g
  exact raised_mate hn (q:=q) ⟨m,rfl,rfl⟩ hz.1 hz.2

private theorem pull_bottom {n : ℕ} (hn : 3≤n) {p q : Pos} {t : Square} {z : ℤ}
    (leg : Legal n p) (bt : Bits t) (b : Bottom (n+1) q) (lo : 0<z)
    (e : liftPos t p=raised q z) : HasDTM n 1 p := by
  obtain ⟨height,_,far,king⟩ := bottom_shape (by omega) b.mate b.rook b.black
  obtain ⟨tx,tx',ty,ty'⟩ := bt
  have black := (onBoard_cast _ _).mp leg.2.2.1
  have rook := (onBoard_cast _ _).mp leg.2.1
  have zero := b.black
  have wk := congrArg Pos.wk e
  have wr := congrArg Pos.wr e
  have bk := congrArg Pos.bk e
  have turn := congrArg Pos.wtm e
  change p.wtm=true at turn
  change (p.wk.1+t.1,p.wk.2+t.2)=q.wk at wk
  change (p.wr.1+t.1,p.wr.2+t.2)=(q.wr.1,z) at wr
  change (p.bk.1+t.1,p.bk.2+t.2)=q.bk at bk
  have wx := congrArg Prod.fst wk; have wy := congrArg Prod.snd wk
  have rx := congrArg Prod.fst wr; have ry := congrArg Prod.snd wr
  have bx := congrArg Prod.fst bk; have by' := congrArg Prod.snd bk
  dsimp only at wx wy rx ry bx by'
  push_cast at king
  have prev := bottom_one hn p.bk.1 p.wk.1 p.wr.1 p.wr.2
    ⟨black.1,black.2.1⟩ ⟨rook.1,rook.2.1⟩ ⟨by omega,rook.2.2.2⟩
    (by rwa [←rx,←bx,add_sub_add_right_eq_sub] at far) (by omega)
  have id : p=⟨(p.wk.1,2),(p.wr.1,p.wr.2),(p.bk.1,0),true⟩ :=
    pos_ext (Prod.ext rfl (by change p.wk.2=2; omega)) rfl
      (Prod.ext rfl (by change p.bk.2=0; omega)) turn
  rw [id]; exact prev

theorem one_pull {n : ℕ} {p : Pos} {t : Square} (hn : 3≤n) (bt : Bits t) (leg : Legal n p)
    (m : HasDTM (n+1) 1 (liftPos t p)) : HasDTM n 1 p := by
  obtain ⟨q,z,b,lo,_,oe⟩ := decompose (by omega) m
  obtain ⟨i,e⟩ := image_of_orbit oe
  rw [map_lift] at e
  have m' := pull_bottom hn ((legal_d4 n i p).mp leg) (bits_d4 i bt) b lo e
  obtain ⟨j,id⟩ := image_of_orbit (orbit_mapPos n i p)
  exact id ▸ one_map j m'

end RookThree

namespace RookThree
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne RookTwo

private theorem black1 {n : ℕ} {p : Pos} (turn : p.wtm=false) : ¬ MateIn n 1 p := by
  intro m
  simp only [MateIn,turn,Bool.false_eq_true,ite_false] at m
  obtain ⟨b,mv,_⟩ := m.1
  exact (m.2 b mv).2.1 trivial

private theorem white2 {n : ℕ} {p : Pos} (turn : p.wtm=true) : ¬ MateIn n 2 p := by
  intro m
  change (if p.wtm then _ else _) at m
  rw [if_pos turn] at m
  obtain ⟨w,r,_,m⟩ := m
  exact black1 (p:=⟨w,r,p.bk,false⟩) rfl m

private theorem one_of_mate {n : ℕ} {p : Pos} (leg : Legal n p) (turn : p.wtm=true)
    (m : MateIn n 1 p) : HasDTM n 1 p := by
  refine ⟨leg,m,?_⟩
  intro j hj
  by_contra! lt
  have : j=0 := by omega
  subst j; exact ((mateIn_zero_iff _ _).mp hj).1 turn

theorem three {n : ℕ} {p : Pos} : HasDTM n 3 p ↔ Legal n p ∧ p.wtm=true ∧
    ¬HasDTM n 1 p ∧ ∃ w r, WMove n p.wk p.wr p.bk w r ∧ HasDTM n 2 ⟨w,r,p.bk,false⟩ := by
  constructor
  · rintro ⟨leg,m,least⟩
    change MateIn n 3 p at m
    change (if p.wtm then _ else _) at m
    cases turn : p.wtm with
    | false =>
      simp only [turn,Bool.false_eq_true,ite_false] at m
      obtain ⟨b,mv,_⟩ := m.1
      exact False.elim (white2 (p:=⟨p.wk,p.wr,b,true⟩) rfl (m.2 b mv).2)
    | true =>
      rw [if_pos turn] at m
      obtain ⟨w,r,mv,h⟩ := m
      refine ⟨leg,rfl,fun e => (by have := least e.2.1; omega),w,r,mv,end_legal leg mv,h,?_⟩
      intro j hj
      by_contra! lt
      have cases' : j=0 ∨ j=1 := by omega
      rcases cases' with rfl|rfl
      · have m1 : MateIn n 1 p := by
          change (if p.wtm then _ else _)
          rw [if_pos turn]
          exact ⟨w,r,mv,hj⟩
        have : 3≤1 := least (show 1∈{j | MateIn n j p} from m1)
        omega
      · exact black1 (p:=⟨w,r,p.bk,false⟩) rfl hj
  · rintro ⟨leg,turn,not_one,w,r,mv,h⟩
    refine ⟨leg,?_,?_⟩
    · change MateIn n 3 p
      change (if p.wtm then _ else _)
      rw [if_pos turn]
      exact ⟨w,r,mv,h.2.1⟩
    · intro j hj
      by_contra! lt
      have cases' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases cases' with rfl|rfl|rfl
      · exact ((mateIn_zero_iff _ _).mp hj).1 turn
      · exact not_one (one_of_mate leg turn hj)
      · exact white2 turn hj

theorem three_map {n : ℕ} {p : Pos} (i : Fin 8) (h : HasDTM n 3 p) : HasDTM n 3 (mapPos n i p) := by
  obtain ⟨leg,turn,n1,w,r,mv,d2⟩ := three.mp h
  refine three.mpr ⟨(legal_d4 _ _ _).mp leg,turn,?_,_,_,(move_d4 _ _ _ _ _ _ _).mp mv,two_map i d2⟩
  intro e
  obtain ⟨j,inv⟩ := image_of_orbit (orbit_mapPos n i p)
  exact n1 (inv ▸ one_map j e)

def Fits (n : ℕ) (p : Pos) : Prop := ∃ x u v z, Shape n x u v z ∧ p.bk=(x-1,0) ∧
    WMove n p.wk p.wr p.bk (u,2) (v,z)

theorem orient {n : ℕ} {p : Pos} (hn : 3≤n) (h : HasDTM n 3 p) :
    ∃ i : Fin 8, Fits n (mapPos n i p) := by
  obtain ⟨_,_,_,w,r,mv,d2⟩ := three.mp h
  obtain ⟨x,u,v,z,s,orb⟩ := represented hn d2
  obtain ⟨i,e⟩ := image_of_orbit orb
  have ew := congrArg Pos.wk e; have er := congrArg Pos.wr e; have eb := congrArg Pos.bk e
  change d4Apply n i w=(u,2) at ew
  change d4Apply n i r=(v,z) at er
  have step := (move_d4 n i _ _ _ _ _).mp mv
  rw [ew,er] at step
  exact ⟨i,x,u,v,z,s,eb,step⟩

end RookThree

namespace RookThree
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne RookTwo

def enlarge (n : ℕ) (p : Pos) := liftPos (pad n p.bk.1,0) p
def shrink (n : ℕ) (p : Pos) := liftPos (-undo n p.bk.1,-undo n p.bk.2) p

theorem enlarge_wins {n : ℕ} (hn : 3≤n) {p : Pos} (h : HasDTM n 3 p) (fits : Fits n p) :
    HasDTM (n+1) 3 (enlarge n p) := by
  obtain ⟨x,u,v,z,s,bk,mv⟩ := fits
  obtain ⟨leg,turn,n1,_⟩ := three.mp h
  have bx : p.bk.1=x-1 := congrArg Prod.fst bk
  let t : Square := (pad n (x-1),0)
  have bt : Bits t := pad_bits _
  unfold enlarge; rw [bx]
  refine three.mpr ⟨legal_tr bt leg,turn,fun win => n1 (one_pull hn bt leg win),_,_,move_tr bt mv,?_⟩
  have win := wins (by omega : 3≤n+1) (keep_shape hn s)
  change HasDTM (n+1) 2 ⟨tr t (u,2),tr t (v,z),tr t p.bk,false⟩
  rw [bk]
  convert win using 1 <;> congr 1 <;> simp [pos,tr,t,Prod.mk.injEq] <;> omega

theorem recovered {n : ℕ} (hn : 3≤n) {p : Pos} (fits : Fits n p) :
    shrink n (enlarge n p)=p ∧ 2*(enlarge n p).bk.1≠(n:ℤ) ∧ 2*(enlarge n p).bk.2≠(n:ℤ) := by
  obtain ⟨_,_,_,_,_,bk,_⟩ := fits
  have y : p.bk.2=0 := congrArg Prod.snd bk
  have r := undo_pad n p.bk.1
  have u0 : undo n 0=0 := by simp [undo]
  refine ⟨?_,r.2,?_⟩
  · apply pos_ext <;> simp [shrink,enlarge,liftPos,tr,r.1,y,u0]
    exact Prod.ext rfl y.symm
  · change 2*(p.bk.2+0)≠(n:ℤ); omega

theorem shrink_map (n : ℕ) (i : Fin 8) (p : Pos)
    (hx : 2*p.bk.1≠(n:ℤ)) (hy : 2*p.bk.2≠(n:ℤ)) :
    shrink n (mapPos (n+1) i p)=mapPos n i (shrink n p) := by
  have flip (b : ℤ) (ne : 2*b≠(n:ℤ)) : undo n ((n:ℤ)-b)=1-undo n b := by
    unfold undo; split <;> split <;> omega
  fin_cases i <;> apply pos_ext <;>
    simp [shrink,mapPos,liftPos,tr,d4Apply,Prod.mk.injEq,flip _ hx,flip _ hy] <;> omega

theorem collision {n : ℕ} (hn : 3≤n) {p q : Pos} (f : Fits n p) (g : Fits n q)
    (e : orbit (n+1) (enlarge n p)=orbit (n+1) (enlarge n q)) : orbit n p=orbit n q := by
  obtain ⟨i,id⟩ := image_of_orbit e
  have back :=  recovered hn f
  have same := congrArg (shrink n) id
  rw [shrink_map n i _ back.2.1 back.2.2,back.1,(recovered hn g).1] at same
  rw [←same,orbit_mapPos]

end RookThree

namespace RookThree
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne RookTwo

private theorem one_close {n : ℕ} {p : Pos} (hn : 3≤n) (h : HasDTM n 1 p) :
    |p.wk.2-p.bk.2|≤2 := by
  obtain ⟨q,z,b,_,_,e⟩ := decompose hn h
  obtain ⟨i,id⟩ := image_of_orbit e.symm
  obtain ⟨height,near,_,_⟩ := bottom_shape hn b.mate b.rook b.black
  have wy := congrArg (fun v : Pos => v.wk.2) id
  have by' := congrArg (fun v : Pos => v.bk.2) id
  have zero := b.black
  rw [abs_le] at near ⊢
  fin_cases i <;> simp [mapPos,d4Apply,raised] at wy by' <;> omega

def witness (n : ℕ) : Pos := ⟨(0,3),((n:ℤ),1),(0,0),true⟩

theorem witness_wins {n : ℕ} (hn : 3≤n) : HasDTM (n+1) 3 (witness n) := by
  have rook_safe : ¬Attacked (0,3) ((n:ℤ),1) (0,0) :=
    not_attacked_skew (by change (n:ℤ)≠0; omega) (by change (1:ℤ)≠0; decide)
  have leg : Legal (n+1) (witness n) := by
    simp [Legal,witness,OnBoard,KAdj,Prod.mk.injEq,rook_safe]; omega
  refine three.mpr ⟨leg,rfl,?_,(1,2),((n:ℤ),1),?_,?_⟩
  · intro h
    have no := one_close (by omega) h
    norm_num [witness] at no
  · left; simp [witness,OnBoard,KAdj,Prod.mk.injEq]; omega
  · apply wins (by omega : 3≤n+1) (x:=1) (u:=1) (v:=(n:ℤ)) (z:=1)
    left; simp; omega

private theorem missed {n : ℕ} (hn : 3≤n) {p : Pos} (leg : Legal n p) (fit : Fits n p) :
    orbit (n+1) (enlarge n p)≠orbit (n+1) (witness n) := by
  intro e
  obtain ⟨i,id⟩ := image_of_orbit e
  have back :=  recovered hn fit
  have eq := congrArg (shrink n) id
  have same : shrink n (witness n)=witness n := by
    apply pos_ext <;> simp [shrink,liftPos,tr,witness,undo]
  rw [shrink_map _ _ _ back.2.1 back.2.2,back.1,same] at eq
  have board := (legal_d4 _ i _).mp leg
  rw [eq] at board
  have on := (onBoard_cast _ _).mp board.2.1
  have hi : (n:ℤ)<(n:ℤ) := on.2.1
  exact lt_irrefl _ hi

abbrev Orb (n : ℕ) := {o : Set Pos // ∃ p, HasDTM n 3 p ∧ o=orbit n p}

private theorem finite_orbits (n : ℕ) :
    {o : Set Pos | ∃ p, HasDTM n 3 p ∧ o=orbit n p}.Finite := by
  have h : {p : Pos | HasDTM n 3 p}.Finite := by
    refine Set.Finite.of_injOn (f:=fun p : Pos => (p.wk,p.wr,p.bk))
      (t:={s | OnBoard n s} ×ˢ {s | OnBoard n s} ×ˢ {s | OnBoard n s}) ?_ ?_
      ((board_finite n).prod ((board_finite n).prod (board_finite n)))
    · intro p hp
      exact ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1⟩
    · intro p hp q hq e
      simp only [Prod.mk.injEq] at e
      exact pos_ext e.1 e.2.1 e.2.2 ((three.mp hp).2.1.trans (three.mp hq).2.1.symm)
  apply (h.image (orbit n)).subset
  rintro o ⟨p,m,rfl⟩
  exact ⟨p,m,rfl⟩

private theorem oriented_rep {n : ℕ} (hn : 3≤n) (o : Orb n) :
    ∃ p, HasDTM n 3 p ∧ Fits n p ∧ orbit n p=o.val := by
  obtain ⟨p,h,e⟩ := o.property
  obtain ⟨i,fit⟩ := orient hn h
  exact ⟨_,three_map i h,fit,(orbit_mapPos n i p).trans e.symm⟩

theorem strict (n : ℕ) (hn : 3≤n) : A n 3<A (n+1) 3 := by
  classical
  choose rep h fit eq using oriented_rep hn
  let f (o : Orb n) : Orb (n+1) := ⟨_,enlarge n (rep o),enlarge_wins hn (h o) (fit o),rfl⟩
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext ((eq a).symm.trans ((collision hn (fit a) (fit b) (congrArg Subtype.val e)).trans (eq b)))
  have not_sur : ¬Function.Surjective f := by
    intro onto
    obtain ⟨a,e⟩ := onto ⟨orbit (n+1) (witness n),_,witness_wins hn,rfl⟩
    exact missed hn (h a).1 (fit a) (congrArg Subtype.val e)
  let : Fintype (Orb n) := (finite_orbits n).fintype
  let : Fintype (Orb (n+1)) := (finite_orbits (n+1)).fintype
  change Nat.card (Orb n)<Nat.card (Orb (n+1))
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f inj not_sur

theorem original : OMA.R_oeis_a358339_R1.H3 := fun n hn _ => strict n hn

end RookThree

theorem OMA.solution : OMA.R_oeis_a358339_R1.H3 := RookThree.original
