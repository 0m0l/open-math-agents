-- Install on the OLD database before the last snapshot. No behavior changes
-- until the guarded INSERT emitted by admin.mjs fence succeeds.
CREATE TABLE IF NOT EXISTS hz_tail(n INTEGER PRIMARY KEY AUTOINCREMENT, id TEXT UNIQUE NOT NULL);
CREATE TRIGGER IF NOT EXISTS hz_record AFTER INSERT ON sub_submissions BEGIN
  INSERT INTO hz_tail(id) VALUES (NEW.id);
END;
CREATE TRIGGER IF NOT EXISTS hz_stop_reservations BEFORE INSERT ON sub_reserve
WHEN EXISTS(SELECT 1 FROM sub_meta WHERE k='hz_fence') BEGIN
  SELECT RAISE(ABORT,'submission writer retired');
END;
CREATE TRIGGER IF NOT EXISTS hz_stop_receipts BEFORE INSERT ON sub_submissions
WHEN EXISTS(SELECT 1 FROM sub_meta WHERE k='hz_fence') BEGIN
  SELECT RAISE(ABORT,'submission writer retired');
END;
CREATE TRIGGER IF NOT EXISTS hz_stop_queue BEFORE UPDATE ON sub_queue
WHEN EXISTS(SELECT 1 FROM sub_meta WHERE k='hz_fence') BEGIN
  SELECT RAISE(ABORT,'queue writer retired');
END;
