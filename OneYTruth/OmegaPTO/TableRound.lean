import OneYTruth.OmegaPTO.TableForeign
import OneYTruth.OmegaPTO.RowPack
import OneYTruth.OmegaPTO.TableSame

/-! Persistent state of the three technical payments. Intermediate
states remember only registered fields below the sentinel, so the
selection survives trimming beyond it. -/
namespace OmegaY.PTO.Table.Ledger.Tracks
open Geometry Geometry.Frame Canonical Expansion Public
open Expansion.Dynamics (Expr)
open scoped Classical
noncomputable section

variable {K r n k c u x i m : Nat} {M : Table K} {H : Word K} {j : Fin K}
  {front : List Nat} {last : Nat} {A B : Mountain} {v : Expr}
  {ha : build (front ++ [last]) = .ok A}
  {D : Ledger (Frame.ofMountain A) r n M}
  {t T f X Y a b : Fin (Frame.ofMountain A).width}
  {s : Tracks D t x}
local notation "F" => Frame.ofMountain A
local notation "T₀" => D.T k j (Word.head j H) c
local notation "P" => H j - 1
local notation "α" => Row.bump (s.gear (H j)) 0
local notation "β" => Row.bump (s.gear (P)) 0

def Progress (s : Tracks D t x) (m i : Nat) (T f X : Fin (F).width) : Prop :=
  m = 0 ∨
  (m = 1 ∧ ∃ a, s.field a ∧ f < a ∧ PTO.Path F (U K r) T a ∧
    PTO.Path F (Row.bump (s.gear i) 0) a X) ∨
  (m = 2 ∧ ∃ a b, s.field a ∧ s.field b ∧ b < X ∧
    Bundle F (U K r) (Row.bump (s.gear i) 0) T f a b)

def Round (s : Tracks D t x) (k c : Nat) (H : Word K) (j : Fin K) (m : Nat) : Prop :=
  D.Foreign k c H j ∧ ∃ f X Y, s.Packet (H j) (D.T k j (Word.head j H) c) f X Y ∧
    s.Progress m (H j-1) (D.T k j (Word.head j H) c) f X

theorem begin_round (s : Tracks D t x) (pay : Payment r n M c u k H) (q : D.Foreign k c H j) :
    s.Round k c H j 0 := by
  have use : D.Uses (H j) (T₀) :=
    ⟨(pay.fits.2 j).trans_lt (pay.cu.trans pay.un),.inr
      ⟨k,j,_,c,pay.kr,D.ticket pay.kr (pay.prefix_ticket j),Word.head_early _ le_rfl,rfl⟩⟩
  obtain ⟨f,X,Y,p⟩ := s.packet use
  exact ⟨q,f,X,Y,p,.inl rfl⟩

theorem high_finite (hk : 0 < K) (r : Nat) {a : Row} (lo : finiteHeight a) : a < U K r := by
  have top := U_band hk r
  have below (d : Nat) (hd : 0 < d) : a.coeff d = 0 := by
    rw [← finite_stem finite_base lo d hd]
    change Row.coeff (1 : Nat) d = 0
    rw [Row.coeff_nat,if_neg hd.ne']
  apply Row.lt_iff.mpr
  exact ⟨K,fun d kd => (below d (hk.trans kd)).trans (top.2 d kd).symm,
    by rw [below _ hk,top.1]; omega⟩

namespace Same
private theorem rigid {L : Nat}
    (sh : Shared A B L) (n : (Frame.ofMountain A).Normal) (m : (Frame.ofMountain B).Normal)
    {a b : Fin (Frame.ofMountain A).width} {x y : Fin (Frame.ofMountain B).width} {δ : Row}
    (h : b.val < L) (ca : x.val = a.val) (cb : y.val = b.val)
    (p : PTO.Path (Frame.ofMountain A) δ a b) : PTO.Path (Frame.ofMountain B) δ x y := by
  obtain ⟨u,v,e,f,d⟩ := sh.path n m p h
  rwa [Fin.ext (e.trans ca.symm),Fin.ext (f.trans cb.symm)] at d

variable {E : Ledger (Frame.ofMountain B) r n M} {t' : Fin (Frame.ofMountain B).width}
  {s' : Tracks E t' x} (e : s.Same s')
  (nf : (Frame.ofMountain A).Normal) (ng : (Frame.ofMountain B).Normal)
  (sh : Shared A B (t.val+1))
local notation "G" => Frame.ofMountain B

include e in
theorem backward {b : Fin (G).width} (g : E.Uses i b) :
    ∃ a, D.Uses i a ∧ b.val = a.val := by
  rcases g with ⟨in',rfl|⟨l,d,z,j,ir,q,rfl,rfl⟩⟩
  · exact ⟨_,⟨in',.inl rfl⟩,e.column in'⟩
  · rw [e.active] at q
    exact ⟨_,⟨in',.inr ⟨_,_,_,_,ir,q,rfl,rfl⟩⟩,e.ticket ir q⟩

include e nf ng sh in
theorem move_bundle {T' f' X' Y' : Fin (G).width}
    (h : Bundle F (U K r) (Row.bump (s.gear i) 0) T f X Y)
    (hx : s.field X) (hy : s.field Y) (in' : i < n)
    (eqt : T'.val = T.val) (eqf : f'.val = f.val)
    (eqx : X'.val = X.val) (eqy : Y'.val = Y.val) :
    Bundle G (U K r) (Row.bump (s'.gear i) 0) T' f' X' Y' := by
  rw [e.gear in']
  have lx := s.end_below nf (Nat.lt_succ_self _) hx
  have ly := s.end_below nf (Nat.lt_succ_self _) hy
  exact ⟨eqf.trans (h.next.trans (congrArg Nat.succ eqt.symm)),
    (eqf.trans_lt (show f.val < X.val from h.before)).trans_eq eqx.symm,rigid sh nf ng lx eqt eqx h.left,
    rigid sh nf ng ly eqt eqy h.right,rigid sh nf ng ly eqx eqy h.tag⟩

include e nf ng sh in
theorem round (pay : Payment r n M c u k H) (h : s.Round k c H j m) :
    s'.Round k c H j m := by
  obtain ⟨q,f,X,Y,p,st⟩ := h
  have a := D.ticket pay.kr (pay.prefix_ticket j)
  have eqt := e.ticket pay.kr a
  have old : E.Foreign k c H j := ⟨q.last,by rw [e.active]; exact q.absent,q.foreign⟩
  obtain ⟨f',hf,ef⟩ := e.field p.first
  obtain ⟨X',hx,ex⟩ := e.field p.second
  obtain ⟨Y',hy,ey⟩ := e.field p.third
  have in' := p.used.1
  have pn := lt_of_le_of_lt (Nat.sub_le (H j) 1) in'
  have used : E.Uses (H j) (E.T k j (Word.head j H) c) :=
    ⟨in',.inr ⟨k,j,_,c,pay.kr,E.ticket pay.kr (pay.prefix_ticket j),Word.head_early _ le_rfl,rfl⟩⟩
  refine ⟨old,f',X',Y',⟨used,e.move_bundle nf ng sh p.body p.second p.third in' eqt ef ex ey,
    hf,hx,hy,?_⟩,?_⟩
  · intro i b u l
    obtain ⟨a,g,ea⟩ := e.backward u
    have oldlt : T₀ < a := by rw [Fin.lt_def,← eqt,← ea]; exact l
    rw [Fin.lt_def,ey,ea]
    exact p.before g oldlt
  rcases st with z|⟨one,a,fa,l,h,g⟩|⟨two,a,b,fa,fb,l,h⟩
  · exact .inl z
  · obtain ⟨a',ha',ea⟩ := e.field fa
    refine .inr (.inl ⟨one,a',ha',(ef.trans_lt (show f.val < a.val from l)).trans_eq ea.symm,
      rigid sh nf ng (s.end_below nf (Nat.lt_succ_self _) fa) eqt ea h,?_⟩)
    rw [e.gear pn]
    exact rigid sh nf ng (s.end_below nf (Nat.lt_succ_self _) p.second) ea ex g
  · obtain ⟨a',ha',ea⟩ := e.field fa
    obtain ⟨b',hb',eb⟩ := e.field fb
    exact .inr (.inr ⟨two,a',b',ha',hb',(eb.trans_lt (show b.val < X.val from l)).trans_eq ex.symm,
      e.move_bundle nf ng sh h fa fb pn eqt ef ea eb⟩)

end Same
end
end OmegaY.PTO.Table.Ledger.Tracks
#print axioms OmegaY.PTO.Table.Ledger.Tracks.Same.round

