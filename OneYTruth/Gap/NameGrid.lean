import OneYTruth.Gap.NameLengths

/-!
# A set graph on the literal grid of nested Kuratowski pairs

Each new leading digit uses one certified multiplication chart.
The proof constructs and compares the graph, including both
endpoints of every closed digit range.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {a b c d e f g i j l o p r s t v w x y z : U} {mul : Bool}

variable {bs : List U} {m : ℕ}

structure Trie (V : ℕ → U → U → Prop) (bs : List U) (b g : U) : Prop where
  clean : ∀ z, Mem V z g → ∃ x y, GridFormula.Word V bs x ∧ Graph.Pair V z x y
  total : ∀ x, GridFormula.Word V bs x → Graph.UniqueAt V g x
  onto : Graph.Onto V g b
  cmp : ∀ x y x' y', Graph.Entry V g x y ∧ Graph.Entry V g x' y' →
    (y = y' → x = x') ∧ (GridFormula.Earlier V bs.length x x' ↔ Mem V y y')

namespace Trie
variable (D : Trie V bs b g)

theorem root (H : HeadData V) (e : Thin.Index.One V b) : ∃ g, Trie V [] b g := by
  obtain ⟨z,l,t⟩ := e
  obtain ⟨p,h⟩ := pair_exists H z z
  obtain ⟨g,r⟩ := double_exists H p p
  have m := (r p).mpr (.inl rfl)
  have entry (x y) : Graph.Entry V g x y ↔ x = z ∧ y = z := by
    constructor
    · rintro ⟨u,d,b⟩
      rcases (r _).mp d with rfl|rfl <;> exact b.injective h
    rintro ⟨rfl,rfl⟩
    exact ⟨_,m,h⟩
  refine ⟨g,?_,?_,?_,?_⟩
  · intro u q
    rcases (r _).mp q with rfl|rfl <;> exact ⟨_,_,l,h⟩
  · intro x v
    obtain rfl := PacketTower.zero_eq H v l
    exact ⟨_,(entry x x).mpr ⟨rfl,rfl⟩,fun _ k => ((entry _ _).mp k).2⟩
  · intro x
    rw [t]
    constructor
    · rintro (rfl|rfl) <;> exact ⟨_,⟨_,m,h⟩⟩
    rintro ⟨u,b⟩
    exact .inl ((entry u x).mp b).2
  rintro x y x' y' ⟨u,v⟩
  obtain ⟨rfl,rfl⟩ := (entry _ _).mp u
  obtain ⟨rfl,rfl⟩ := (entry _ _).mp v
  exact ⟨fun _ => rfl,iff_of_false id (l _)⟩

include D in
theorem typed (h : Graph.Entry V g x y) : GridFormula.Word V bs x ∧ Mem V y b := by
  refine ⟨?_,(D.onto _).mpr ⟨_,h⟩⟩
  obtain ⟨z,m,t⟩ := h
  obtain ⟨i,j,l,q⟩ := D.clean _ m
  exact (t.injective q).1.symm ▸ l

def Branch (V : ℕ → U → U → Prop) (g h x y : U) :=
  ∃ i u j, Graph.Pair V x i u ∧ Graph.Entry V g u j ∧ Thin.Index.Row V h i j y

variable (A : PacketTower.Chart V true b s d)
theorem branch_small (H : HeadData V) : Small₂ V (Branch V g A.graph) := by
  obtain ⟨w,h⟩ := PacketTower.parts H g
  intro X Γ x y p q
  let i := Term.snd Γ (id : U → U)
  let u := Term.snd (up Γ (id : U → U)) (id : U → U)
  let j := Term.snd (up (up Γ (id : U → U)) id) (id : U → U)
  have z := PacketTower.exists_mem (Term.const s) (PacketTower.exists_mem (Term.const w)
    (PacketTower.exists_mem (Term.const b)
      (((PacketTower.pair (((p.fst id).fst id).fst id) ((i.fst id).fst id) (u.fst id))).and
        ((Def.entry (Term.const g) (u.fst id) j).and
          (PacketTower.row H A.graph ((i.fst id).fst id) j (((q.fst id).fst id).fst id))))))
  apply z.congr
  intro t
  constructor
  · rintro ⟨a,_,v,_,l,_,k⟩
    exact ⟨a,v,l,k⟩
  rintro ⟨a,v,l,k,e,r⟩
  obtain ⟨m,n⟩ := (A.clean.typed r).1
  obtain ⟨j,u,d⟩ := e
  exact ⟨a,m,v,(h j u _ _ d).1,l,n,k,⟨j,u,d⟩,r⟩

include D in
theorem cons (H : HeadData V) (e : Check.Succ V a s) (f' : Draws V f (Branch V g A.graph)) :
    Trie V (a::bs) d f := by
  have graph := f'.entry H
  refine ⟨?_,?_,?_,?_⟩
  · intro z m
    obtain ⟨x,y,p,i,u,j,l,r,t⟩ := (f' _).mp m
    exact ⟨x,y,⟨i,u,l,(e _).mp (A.clean.typed t).1.1,(D.typed r).1⟩,p⟩
  · rintro x ⟨i,u,l,m,h⟩
    obtain ⟨j,r,b⟩ := D.total _ h
    obtain ⟨y,t⟩ := A.total _ _ ⟨(e _).mpr m,(D.typed r).2⟩
    refine ⟨y,(graph _ _).mpr ⟨_,_,_,l,r,t⟩,fun z q => ?_⟩
    obtain ⟨i',u',j',l',r',t'⟩ := (graph _ _).mp q
    obtain ⟨rfl,rfl⟩ := l.injective l'
    exact (A.cmp _ _ _ t' _ _ _ t).1.mpr ⟨rfl,b _ r'⟩
  · intro y
    constructor
    · intro m
      obtain ⟨i,j,t⟩ := A.onto y m
      obtain ⟨u,r⟩ := (D.onto j).mp (A.clean.typed t).1.2
      obtain ⟨x,p⟩ := pair_exists H i u
      exact ⟨x,(graph _ _).mpr ⟨_,_,_,p,r,t⟩⟩
    rintro ⟨x,h⟩
    obtain ⟨_,_,_,_,_,t⟩ := (graph _ _).mp h
    exact (A.clean.typed t).2
  rintro x y x' y' ⟨h,k⟩
  obtain ⟨i,u,j,p,r,t⟩ := (graph _ _).mp h
  obtain ⟨i',u',j',p',r',t'⟩ := (graph _ _).mp k
  have B := A.cmp _ _ _ t _ _ _ t'
  have E := D.cmp _ _ _ _ ⟨r,r'⟩
  constructor
  · intro v
    obtain ⟨rfl,v⟩ := B.1.mp v
    obtain rfl := E.1 v
    exact Val.Bounded.pair_unique H p p'
  rw [B.2]
  constructor
  · rintro ⟨a,b,c,d,l,m,q⟩
    obtain ⟨rfl,rfl⟩ := p.injective l
    obtain ⟨rfl,rfl⟩ := p'.injective m
    exact (or_congr Iff.rfl (and_congr Iff.rfl E.2)).mp q
  intro v
  exact ⟨i,u,i',u',p,p',(or_congr Iff.rfl (and_congr Iff.rfl E.2)).mpr v⟩

end Trie
end OmegaY.PTO.Gap.Thin.HeadClock

namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)

variable {a b d s g n : S.Obj}
include M

theorem cons {bs : List S.Obj} (D : Trie P bs b g) (e : Check.Succ P a s)
    (p : Thin.Index.Times P b s d) : ∃ f, Trie P (a::bs) d f := by
  obtain ⟨A⟩ := PacketTower.chart p
  obtain ⟨w,l⟩ := PacketTower.parts M.head g
  obtain ⟨i,t,u,_,c⟩ := M.enlarge s w
  have tr := (M.tower.step i).tr
  obtain ⟨f,h⟩ := M.plot (a := M.level i) (b := d) (Trie.branch_small (g := g) A M.head) (by
    rintro x y ⟨j,v,k,p,r,t'⟩
    have m := (A.clean.typed t').1.1
    obtain ⟨z,q,e⟩ := r
    obtain ⟨x',b,k⟩ := c.pair _ _ (tr _ t _ m) (tr _ u _ (l z q _ _ e).1)
    exact ⟨Val.Bounded.pair_unique M.head k p ▸ b,(A.clean.typed t').2⟩)
  exact ⟨f,D.cons A M.head e h⟩

theorem trie {m : ℕ} (e : Check.Succ P a s) (p : Thin.Index.Power P m s b) :
    ∃ g, Trie P (List.replicate m a) b g := by
  induction m generalizing b with
  | zero => exact Trie.root M.head p.2
  | succ m ih =>
    obtain ⟨c,l,t⟩ := p
    obtain ⟨g,h⟩ := ih l
    rw [List.replicate_succ]
    exact M.cons h e t

theorem grid {m : ℕ} (on' : Head.Ord P n) (oa : Head.Ord P a)
    (h : Check.Length P m n a d) : ∃ f, GridFormula.IsGrid P m n a d f := by
  obtain ⟨s,t,b,e,p,k,w⟩ := h
  obtain ⟨g,h⟩ := M.trie e k
  obtain ⟨f,r⟩ := M.cons h p w
  exact ⟨f,on',oa,w.2.2.1,r.clean,r.total,r.onto,by simpa using r.cmp⟩

#print axioms grid
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
