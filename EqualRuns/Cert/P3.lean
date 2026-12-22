module
public import EqualRuns.Finite
@[expose] public section
namespace C22

/-- Certificate for the order 3: 2 inequalities. -/
def cert3 : List Step := [
  { row := [-1, 0, 1]
    rays := [[0, 1, 0], [0, 0, 1], [1, 0, 1]]
    certs := [(1, [0, 0, 1])]
    A := 1, G := 0x100020003, w := 1
    W := 0x3 },
  { row := [0, 1, 0]
    rays := [[0, 1, 0], [0, 0, 1], [1, 0, 1]]
    certs := []
    A := 0, G := 0x10002, w := 0
    W := 0x0 }]

theorem check3 : allOK 3 3 cert3 = true := by decide +kernel
end C22
