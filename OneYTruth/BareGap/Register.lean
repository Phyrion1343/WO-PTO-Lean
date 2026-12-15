import OneYTruth.BareGap.Address

/-! Finite records for a moving or a static price. A static digit is stored
as the current target, so the code of an old record never needs the
height of the entire head. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {s t : Addr H r} {x y : Axis H} {z : U}

def stamp (d : ℕ) (s : Addr H r) :=
  if s.band.val < d then s.digits 0 else s.target

theorem stamp_le (h : Live d s) : stamp d s ≤ s.target := by
  unfold stamp
  split
  · next p => exact (h.resolve_right (fun q => p.not_ge q.1)).2.le
  exact le_rfl

theorem restore_stamp (h : Live d s) :
    s.digits 0 = if s.band.val < d then stamp d s else a H := by
  split
  · next l => rw [stamp,if_pos l]
  next l => exact (h.resolve_left (fun q => l q.1)).2

def Quad (V : ℕ → U → U → Prop) (z i b j x : U) :=
  ∃ e, Mem V e z ∧ ∃ l, Mem V l e ∧ ∃ v, Mem V v e ∧
     Graph.Pair V z l v ∧ Graph.Pair V l i b ∧ Graph.Pair V v j x

theorem Quad.make {i b j x l v : U} (z₀ : Graph.Pair V z l v)
    (a₀ : Graph.Pair V l i b) (b₀ : Graph.Pair V v j x) : Quad V z i b j x := by
  obtain ⟨_,e,_,f,g⟩ := z₀
  exact ⟨_,(g _).mpr (.inr rfl),_,(f _).mpr (.inl rfl),_,(f _).mpr (.inr rfl),
    ⟨_,_,by assumption,f,g⟩,a₀,b₀⟩

theorem Quad.unique {i b j x i' b' j' x' : U}
    (l : Quad V z i b j x) (v : Quad V z i' b' j' x') :
    (i = i' ∧ b = b') ∧ (j = j' ∧ x = x') := by
  obtain ⟨_,_,_,_,_,_,q,p,t⟩ := l
  obtain ⟨_,_,_,_,_,_,r,f,g⟩ := v
  obtain ⟨rfl,rfl⟩ := q.injective r
  exact ⟨p.injective f,t.injective g⟩

def Record (d : ℕ) (A : Raw (Tests V)) (z : U) (s : Addr H r) (x : Axis H) :=
  Quad V z (num A s.band.val) s.target.val (stamp d s).val x.val

def fetch (d : ℕ) (A : Raw (Tests V)) (g : U) : MatrixState H r :=
  fun s x => ∃ z, Mem V z g ∧ Record d A z s x

theorem Record.unique (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Live d s) (q : Live d t) (b : Record d A z s x) (c : Record d A z t y) :
    s = t ∧ x = y := by
  letI := numOrder H
  obtain ⟨⟨i,j⟩,k,l⟩ := Quad.unique b c
  have f : s.band = t.band := Fin.ext (h.numerals.injective (Subtype.ext i))
  have e := Axis.injective j
  have u : s.digits = t.digits := by
    funext m
    rw [Subsingleton.elim m 0,restore_stamp p,restore_stamp q,f,Axis.injective k]
  refine ⟨?_,Axis.injective l⟩
  cases s; cases t; simp only at e f u; subst_vars; rfl


end OmegaY.PTO.Gap.Thin.Bare.Endpoint
