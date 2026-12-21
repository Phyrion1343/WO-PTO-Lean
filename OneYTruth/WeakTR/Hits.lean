import OneYTruth.WeakTR.Theta

/-! Verify the real bad cells on the path from [1,4]. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def w0 : ZeroY.Expr := ⟨[1,4], by simp [ZeroY.Legal]⟩
theorem hit0 : Hit w0 2 0 0 := ⟨rfl,rfl⟩

def w1 : ZeroY.Expr := ⟨[1,3,5], by simp [ZeroY.Legal]⟩
theorem hit1 : Hit w1 1 0 0 := ⟨rfl,rfl⟩

def w2 : ZeroY.Expr := ⟨[1,3,4,3], by simp [ZeroY.Legal]⟩
theorem hit2 : Hit w2 1 0 0 := ⟨rfl,rfl⟩

def w3 : ZeroY.Expr := ⟨[1,3,4,2,5,9], by simp [ZeroY.Legal]⟩
theorem hit3 : Hit w3 0 1 4 := ⟨rfl,rfl⟩

def w4 : ZeroY.Expr := ⟨[1,3,4,2,5,8,11], by simp [ZeroY.Legal]⟩
theorem hit4 : Hit w4 1 0 3 := ⟨rfl,rfl⟩

def w5 : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,5], by simp [ZeroY.Legal]⟩
theorem hit5 : Hit w5 1 0 3 := ⟨rfl,rfl⟩

def w6 : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,18], by simp [ZeroY.Legal]⟩
theorem hit6 : Hit w6 0 2 7 := ⟨rfl,rfl⟩

end OneY.WeakTR
